/*
 * «Премио» — Node-сервер: раздаёт статику, принимает заказы/заявки,
 * отдаёт каталог из data/catalog.json и обслуживает скрытую админ-панель.
 * Зависимость одна: nodemailer (если его нет — сервер всё равно работает
 * и сохраняет заказы в data/orders.json).
 *
 * Запуск: npm install && npm start  (настройки — в файле .env, см. .env.example)
 */
'use strict';

const http = require('http');
const fs = require('fs');
const fsp = fs.promises;
const path = require('path');
const net = require('net');
const crypto = require('crypto');
const { createCatalogStore } = require('./lib/catalog');
const { createOrdersStore, DAY_MS } = require('./lib/orders');
const { createAdmin, SESSION_TTL_MS } = require('./lib/admin');
const DATA = require('./assets/js/data.js');

const ROOT = __dirname;
const MAX_QTY = 20;
const MAX_ROWS = 40;
const BODY_LIMIT = 32 * 1024;
const ADMIN_BODY_LIMIT = 512 * 1024;
const RATE_LIMIT = 8;
const RATE_WINDOW_MS = 10 * 60 * 1000;
const ADMIN_COOKIE = 'premio_admin';
const ADMIN_HEADERS = { 'X-Robots-Tag': 'noindex, nofollow, noarchive' };

/* ---------- Настройки из .env ---------- */

function loadEnv(file) {
  if (!fs.existsSync(file)) return;
  const text = fs.readFileSync(file, 'utf8');
  text.split(/\r?\n/).forEach((rawLine) => {
    const line = rawLine.trim();
    if (!line || line.startsWith('#')) return;
    const eq = line.indexOf('=');
    if (eq === -1) return;
    const key = line.slice(0, eq).trim();
    let value = line.slice(eq + 1).trim();
    if ((value.startsWith('"') && value.endsWith('"')) || (value.startsWith("'") && value.endsWith("'"))) {
      value = value.slice(1, -1);
    }
    if (key && !(key in process.env)) process.env[key] = value;
  });
}
loadEnv(path.join(ROOT, '.env'));

const PORT = Number(process.env.PORT) || 3000;
const HOST = process.env.HOST || '0.0.0.0';
const ORDER_EMAIL = (process.env.ORDER_EMAIL || '').trim();
const SMTP_HOST = (process.env.SMTP_HOST || '').trim();
const SMTP_PORT = Number(process.env.SMTP_PORT) || 465;
const SMTP_SECURE = process.env.SMTP_SECURE ? !/^(false|0|no)$/i.test(process.env.SMTP_SECURE) : SMTP_PORT === 465;
const SMTP_USER = (process.env.SMTP_USER || '').trim();
const SMTP_PASS = process.env.SMTP_PASS || '';
const SMTP_FROM = (process.env.SMTP_FROM || '').trim() || SMTP_USER;

/* Каталог данных можно переопределить переменными окружения (удобно для тестов). */
const DATA_DIR = path.resolve(ROOT, process.env.PREMIO_DATA_DIR || 'data');
const LEGACY_ORDERS_DIR = path.resolve(ROOT, process.env.PREMIO_LEGACY_ORDERS_DIR || 'orders');
const RETENTION_DAYS = (() => {
  const value = Number(process.env.ORDER_RETENTION_DAYS);
  return Number.isFinite(value) && value >= 1 && value <= 3650 ? Math.floor(value) : 30;
})();

const RESERVED_ADMIN_PATHS = new Set([
  '/admin', '/administrator', '/panel', '/login', '/dashboard', '/manager', '/cms',
  '/wp-admin', '/wp-login', '/backend', '/control', '/auth', '/account'
]);

function normalizeAdminPath(raw) {
  let value = String(raw || '').trim();
  if (!value) return '';
  if (!value.startsWith('/')) value = '/' + value;
  value = value.replace(/\/+$/, '');
  if (!/^\/[A-Za-z0-9][A-Za-z0-9_/-]{4,79}$/.test(value)) return '';
  if (value.includes('//') || value.includes('..')) return '';
  if (value === '/api' || value.startsWith('/api/')) return '';
  if (value === '/assets' || value.startsWith('/assets/')) return '';
  if (RESERVED_ADMIN_PATHS.has(value.toLowerCase())) return '';
  return value;
}
const ADMIN_PATH = normalizeAdminPath(process.env.ADMIN_PATH);

let nodemailer = null;
try { nodemailer = require('nodemailer'); } catch (error) { nodemailer = null; }

let transporter = null;
if (nodemailer && ORDER_EMAIL && SMTP_HOST) {
  const options = { host: SMTP_HOST, port: SMTP_PORT, secure: SMTP_SECURE };
  if (SMTP_USER && SMTP_PASS) options.auth = { user: SMTP_USER, pass: SMTP_PASS };
  transporter = nodemailer.createTransport(options);
}
const emailReady = Boolean(transporter);

let catalogStore = null;
let ordersStore = null;
let admin = null;

/* ---------- Утилиты ---------- */

function esc(value) {
  return String(value == null ? '' : value).replace(/[&<>"']/g, (ch) => (
    { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[ch]
  ));
}

function cleanStr(value, max) {
  return String(value == null ? '' : value)
    .replace(/[\u0000-\u0008\u000B\u000C\u000E-\u001F\u007F]/g, '')
    .trim()
    .slice(0, max);
}

function isPhone(value) {
  const digits = String(value || '').replace(/\D/g, '');
  return digits.length === 11 && digits.charAt(0) === '7';
}

function priceNum(value) {
  return new Intl.NumberFormat('ru-RU').format(Math.round(Number(value) || 0)).replace(/\s/g, ' ');
}

function priceText(value) {
  return priceNum(value) + ' ₽';
}

function priceHtml(value) {
  return priceNum(value).replace(/ /g, '&nbsp;') + '&nbsp;₽';
}

function moscowNow() {
  const parts = new Intl.DateTimeFormat('ru-RU', {
    timeZone: 'Europe/Moscow', year: 'numeric', month: '2-digit', day: '2-digit',
    hour: '2-digit', minute: '2-digit', hour12: false
  }).formatToParts(new Date()).reduce((acc, p) => { acc[p.type] = p.value; return acc; }, {});
  return parts;
}

function todayMoscowIso() {
  const p = moscowNow();
  return p.year + '-' + p.month + '-' + p.day;
}

function formatIsoDate(iso) {
  const m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(String(iso || ''));
  return m ? m[3] + '.' + m[2] + '.' + m[1] : String(iso || '');
}

function makeId(prefix) {
  const p = moscowNow();
  const random = String(Math.floor(1000 + Math.random() * 9000));
  return prefix + '-' + p.year.slice(2) + p.month + p.day + '-' + random;
}

function moscowStamp() {
  const p = moscowNow();
  return p.day + '.' + p.month + '.' + p.year + ', ' + p.hour + ':' + p.minute + ' (МСК)';
}

function httpError(status, message) {
  const error = new Error(message);
  error.status = status;
  return error;
}

function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function isLoopback(address) {
  return address === '127.0.0.1' || address === '::1' || address === '::ffff:127.0.0.1';
}

function validIp(value) {
  let ip = String(value || '').trim();
  if (ip.startsWith('::ffff:')) ip = ip.slice(7);
  return net.isIP(ip) ? ip : '';
}

/*
 * IP клиента. Заголовкам Cloudflare / X-Forwarded-For доверяем только когда
 * запрос пришёл с localhost (так работает cloudflared на этом же сервере).
 */
function clientIp(req) {
  const remote = req.socket.remoteAddress || 'unknown';
  if (!isLoopback(remote)) return remote;
  const cf = validIp(req.headers['cf-connecting-ip']);
  if (cf) return cf;
  const forwarded = String(req.headers['x-forwarded-for'] || '').split(',')[0];
  const parsed = validIp(forwarded);
  if (parsed) return parsed;
  return remote;
}

/* ---------- Валидация ---------- */

function validateCustomer(raw, options) {
  const c = raw && typeof raw === 'object' ? raw : {};
  const errors = [];
  const customer = {};

  customer.name = cleanStr(c.name, 80);
  if (customer.name.length < 2) errors.push('Укажите имя (минимум 2 символа).');
  if (String(c.name || '').length > 80) errors.push('Слишком длинное имя.');

  customer.phone = cleanStr(c.phone, 30);
  if (!isPhone(customer.phone)) errors.push('Укажите телефон в формате +7 (999) 123-45-67.');

  customer.car = cleanStr(c.car, 120);
  if (options && options.carRequired && customer.car.length < 2) errors.push('Напишите марку и модель автомобиля.');

  if (String(c.comment || '').length > 1000) errors.push('Комментарий длиннее 1000 символов.');
  customer.comment = cleanStr(c.comment, 1000);

  return { errors, customer };
}

function validateOrder(body) {
  const { errors, customer } = validateCustomer(body.customer, { carRequired: false });
  const c = body.customer && typeof body.customer === 'object' ? body.customer : {};
  const catalog = catalogStore ? catalogStore.getMap() : new Map();

  customer.vin = cleanStr(c.vin, 20).replace(/\s+/g, '').toUpperCase();
  if (customer.vin && !/^[A-Z0-9]{5,20}$/.test(customer.vin)) errors.push('Проверьте VIN: обычно это 17 латинских букв и цифр.');
  customer.contact = cleanStr(c.contact, 40) || 'Не указано';

  const rawItems = Array.isArray(body.items) ? body.items.slice(0, MAX_ROWS + 1) : [];
  if (!rawItems.length) errors.push('Корзина пуста.');
  if (rawItems.length > MAX_ROWS) errors.push('Слишком много позиций в одном заказе — позвоните нам.');

  const lines = [];
  rawItems.slice(0, MAX_ROWS).forEach((row) => {
    if (!row || typeof row !== 'object') { errors.push('Некорректная позиция заказа.'); return; }
    const item = catalog.get(String(row.id || ''));
    if (!item) { errors.push('Неизвестная позиция заказа. Обновите страницу и добавьте услугу или товар заново.'); return; }
    const qty = Number(row.qty);
    if (!Number.isInteger(qty) || qty < 1 || qty > MAX_QTY) { errors.push('Некорректное количество: ' + item.name + '.'); return; }
    lines.push({ id: item.id, sku: item.sku, name: item.name, type: item.type, unit: item.unit, price: item.price, qty, sum: item.price * qty });
  });

  const total = lines.reduce((sum, line) => sum + line.sum, 0);
  return { errors, customer, lines, total };
}

function validateBooking(body) {
  const { errors, customer } = validateCustomer(body.customer, { carRequired: true });
  const c = body.customer && typeof body.customer === 'object' ? body.customer : {};

  customer.year = cleanStr(c.year, 4);
  if (customer.year) {
    const y = Number(customer.year);
    const maxYear = new Date().getFullYear() + 1;
    if (!/^(19|20)\d{2}$/.test(customer.year) || y < 1950 || y > maxYear) errors.push('Проверьте год выпуска автомобиля.');
  }

  customer.service = cleanStr(c.service, 40) || 'consult';
  customer.serviceTitle = cleanStr(c.serviceTitle, 140) || 'Подскажите, что нужно';

  customer.date = cleanStr(c.date, 10);
  customer.dateLabel = '';
  if (customer.date) {
    if (!/^\d{4}-\d{2}-\d{2}$/.test(customer.date) || Number.isNaN(new Date(customer.date + 'T00:00:00').getTime())) {
      errors.push('Некорректная дата. Выберите дату в календаре.');
      customer.date = '';
    } else if (customer.date < todayMoscowIso()) {
      errors.push('Дата уже прошла — выберите сегодня или позже.');
    } else {
      customer.dateLabel = formatIsoDate(customer.date);
    }
  }

  customer.time = cleanStr(c.time, 60);
  customer.source = cleanStr(body.source, 20) || 'booking';
  return { errors, customer };
}

/* ---------- Письма ---------- */

function emailShell(title, inner) {
  return '<!DOCTYPE html><html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">' +
    '<title>' + esc(title) + '</title></head>' +
    '<body style="margin:0;padding:24px 12px;background:#f1f3f5;color:#14181c;font-family:\'Helvetica Neue\',Helvetica,sans-serif;font-size:15px;line-height:1.5;">' +
    '<table role="presentation" width="100%" cellpadding="0" cellspacing="0" style="max-width:660px;margin:0 auto;background:#ffffff;border:1px solid #d7dce1;">' +
    '<tr><td style="padding:18px 24px;background:#0E1114;color:#E9EDF0;font-size:13px;letter-spacing:.08em;text-transform:uppercase;">' +
    '<b>ПРЕМИО</b> &nbsp;·&nbsp; <span style="color:#E0C341;">' + esc(title) + '</span></td></tr>' +
    '<tr><td style="padding:24px;">' + inner + '</td></tr>' +
    '<tr><td style="padding:16px 24px;border-top:1px solid #e1e5e9;font-size:12px;color:#5a6570;line-height:1.55;">' +
    'Автотехцентр «Премио», Москва, Перовская ул., 68Б · ежедневно 09:00–20:00 · +7 (926) 216-34-29<br>' +
    'Письмо сформировано автоматически сайтом. Ответьте на него, чтобы написать клиенту, если он оставил почту.' +
    '</td></tr></table></body></html>';
}

function metaTable(rows) {
  const tr = rows.filter(Boolean).map((row) => (
    '<tr>' +
    '<td style="padding:8px 12px 8px 0;border-bottom:1px solid #e6e9ec;color:#5a6570;font-size:13px;white-space:nowrap;vertical-align:top;">' + esc(row[0]) + '</td>' +
    '<td style="padding:8px 0;border-bottom:1px solid #e6e9ec;color:#14181c;font-size:15px;vertical-align:top;">' + esc(row[1]).replace(/\n/g, '<br>') + '</td>' +
    '</tr>'
  )).join('');
  return '<table role="presentation" width="100%" cellpadding="0" cellspacing="0" style="border-collapse:collapse;">' + tr + '</table>';
}

function buildOrderEmail(order) {
  const c = order.customer;
  const rowsHtml = order.lines.map((line) => (
    '<tr>' +
    '<td style="padding:9px 8px 9px 0;border-bottom:1px solid #e6e9ec;font-size:12px;color:#5a6570;white-space:nowrap;">' + esc(line.sku) + '</td>' +
    '<td style="padding:9px 8px;border-bottom:1px solid #e6e9ec;">' + esc(line.name) + '<br><span style="font-size:12px;color:#5a6570;">' + esc(line.unit) + '</span></td>' +
    '<td style="padding:9px 8px;border-bottom:1px solid #e6e9ec;text-align:center;white-space:nowrap;">' + line.qty + ' шт.</td>' +
    '<td style="padding:9px 0 9px 8px;border-bottom:1px solid #e6e9ec;text-align:right;white-space:nowrap;">' + priceHtml(line.sum) + '</td>' +
    '</tr>'
  )).join('');

  const inner =
    '<h1 style="margin:0 0 4px;font-size:21px;line-height:1.3;color:#0E1114;">Заказ № ' + esc(order.id) + '</h1>' +
    '<p style="margin:0 0 18px;color:#5a6570;font-size:13px;">Создан ' + esc(order.createdLabel) + '</p>' +
    '<table role="presentation" width="100%" cellpadding="0" cellspacing="0" style="border-collapse:collapse;margin-bottom:20px;">' +
    '<tr><th align="left" style="padding:0 8px 8px 0;border-bottom:2px solid #0E1114;font-size:12px;text-transform:uppercase;letter-spacing:.06em;color:#5a6570;">Код</th>' +
    '<th align="left" style="padding:0 8px 8px;border-bottom:2px solid #0E1114;font-size:12px;text-transform:uppercase;letter-spacing:.06em;color:#5a6570;">Позиция</th>' +
    '<th align="center" style="padding:0 8px 8px;border-bottom:2px solid #0E1114;font-size:12px;text-transform:uppercase;letter-spacing:.06em;color:#5a6570;">Кол-во</th>' +
    '<th align="right" style="padding:0 0 8px 8px;border-bottom:2px solid #0E1114;font-size:12px;text-transform:uppercase;letter-spacing:.06em;color:#5a6570;">Сумма</th></tr>' +
    rowsHtml +
    '<tr><td colspan="3" style="padding:12px 8px 0 0;text-align:right;font-weight:bold;">Итого ориентировочно</td>' +
    '<td style="padding:12px 0 0 8px;text-align:right;font-weight:bold;font-size:17px;white-space:nowrap;">' + priceHtml(order.total) + '</td></tr>' +
    '</table>' +
    '<p style="margin:0 0 18px;padding:10px 12px;background:#fbf6dd;border-left:3px solid #E0C341;font-size:13px;color:#3c3a2a;">Цены стартовые. Итоговую сумму мастер подтверждает после осмотра автомобиля и согласует с клиентом до начала работ.</p>' +
    '<h2 style="margin:0 0 8px;font-size:15px;color:#0E1114;">Клиент</h2>' +
    metaTable([
      ['Имя', c.name],
      ['Телефон', c.phone],
      c.car ? ['Автомобиль', c.car] : null,
      c.vin ? ['VIN', c.vin] : null,
      ['Удобная связь', c.contact],
      c.comment ? ['Комментарий', c.comment] : null
    ]);

  const textLines = [
    'Заказ № ' + order.id + ' с сайта «Премио»',
    'Создан: ' + order.createdLabel,
    '',
    'Состав заказа:',
    ...order.lines.map((line) => '  ' + line.sku + ' · ' + line.name + ' — ' + line.qty + ' шт. × ' + (line.type === 'work' ? 'от ' : '') + priceText(line.price) + ' = ' + priceText(line.sum)),
    '',
    'Итого ориентировочно: ' + priceText(order.total),
    '(Цены стартовые, итог подтверждает мастер после осмотра.)',
    '',
    'Клиент:',
    '  Имя: ' + c.name,
    '  Телефон: ' + c.phone,
    c.car ? '  Автомобиль: ' + c.car : null,
    c.vin ? '  VIN: ' + c.vin : null,
    '  Удобная связь: ' + c.contact,
    c.comment ? '  Комментарий: ' + c.comment : null
  ].filter((line) => line !== null);

  return {
    subject: 'Заказ № ' + order.id + ' с сайта «Премио» — ' + c.name + ', ' + priceText(order.total),
    html: emailShell('Заказ № ' + order.id, inner),
    text: textLines.join('\n')
  };
}

function buildBookingEmail(booking) {
  const c = booking.customer;
  const inner =
    '<h1 style="margin:0 0 4px;font-size:21px;line-height:1.3;color:#0E1114;">Запись на осмотр № ' + esc(booking.id) + '</h1>' +
    '<p style="margin:0 0 18px;color:#5a6570;font-size:13px;">Создана ' + esc(booking.createdLabel) + '</p>' +
    metaTable([
      ['Имя', c.name],
      ['Телефон', c.phone],
      ['Автомобиль', c.car + (c.year ? ', ' + c.year + ' г.' : '')],
      ['Что нужно', c.serviceTitle],
      c.dateLabel ? ['Желаемая дата', c.dateLabel] : null,
      c.time ? ['Удобное время', c.time] : null,
      c.comment ? ['Комментарий', c.comment] : null,
      ['Источник', c.source === 'home' ? 'Форма на главной странице' : 'Страница «Запись на осмотр»']
    ]) +
    '<p style="margin:18px 0 0;padding:10px 12px;background:#f1f3f5;border-left:3px solid #0E1114;font-size:13px;color:#3c4045;">Дата и время предварительные: мастер связывается с клиентом и подтверждает запись.</p>';

  const textLines = [
    'Запись на осмотр № ' + booking.id + ' с сайта «Премио»',
    'Создана: ' + booking.createdLabel,
    '',
    'Имя: ' + c.name,
    'Телефон: ' + c.phone,
    'Автомобиль: ' + c.car + (c.year ? ', ' + c.year + ' г.' : ''),
    'Что нужно: ' + c.serviceTitle,
    c.dateLabel ? 'Желаемая дата: ' + c.dateLabel : null,
    c.time ? 'Удобное время: ' + c.time : null,
    c.comment ? 'Комментарий: ' + c.comment : null,
    'Источник: ' + (c.source === 'home' ? 'форма на главной' : 'страница записи'),
    '',
    'Дата и время предварительные — запись подтверждает мастер.'
  ].filter((line) => line !== null);

  return {
    subject: 'Запись на осмотр № ' + booking.id + ' — ' + c.name + ', ' + c.car,
    html: emailShell('Запись на осмотр', inner),
    text: textLines.join('\n')
  };
}

/* ---------- Сохранение и отправка ---------- */

async function sendEmail(mail) {
  if (!transporter) return false;
  try {
    await transporter.sendMail({
      from: SMTP_FROM,
      to: ORDER_EMAIL,
      subject: mail.subject,
      text: mail.text,
      html: mail.html
    });
    return true;
  } catch (error) {
    console.error('[mail] не удалось отправить письмо:', error.message);
    return false;
  }
}

async function processOrder(body, page) {
  const result = validateOrder(body);
  if (result.errors.length) throw httpError(400, result.errors[0]);

  const order = {
    id: makeId('P'),
    kind: 'order',
    createdAt: new Date().toISOString(),
    createdLabel: moscowStamp(),
    customer: result.customer,
    lines: result.lines,
    total: result.total,
    page: cleanStr(page, 200),
    emailSent: false
  };

  const mail = buildOrderEmail(order);
  let stored = false;

  // Сначала сохраняем в общий data/orders.json, затем пробуем отправить письмо
  try {
    await ordersStore.add(order);
    stored = true;
  } catch (error) {
    console.error('[order] не удалось сохранить заказ:', error.message);
    if (!transporter) throw httpError(500, 'Не удалось сохранить заказ. Позвоните нам: +7 (926) 216-34-29.');
  }

  let emailSent = false;
  if (transporter) {
    emailSent = await sendEmail(mail);
    if (emailSent && stored) {
      order.emailSent = true;
      try { await ordersStore.update(order.id, { emailSent: true }); } catch (error) {
        console.error('[order] не удалось отметить отправку письма:', error.message);
      }
    }
  }

  const delivery = emailSent ? 'email' : 'saved';
  console.log('[order] ' + order.id + ' · ' + order.lines.length + ' поз. · ' + priceText(order.total) + ' · доставка: ' + delivery + ' · сохранено: ' + (stored ? 'да' : 'нет'));
  return { ok: true, id: order.id, delivery, emailConfigured: emailReady };
}

async function processBooking(body) {
  const result = validateBooking(body);
  if (result.errors.length) throw httpError(400, result.errors[0]);

  const booking = {
    id: makeId('Z'),
    kind: 'booking',
    createdAt: new Date().toISOString(),
    createdLabel: moscowStamp(),
    customer: result.customer,
    page: cleanStr(body.page, 200),
    emailSent: false
  };

  const mail = buildBookingEmail(booking);
  let stored = false;

  try {
    await ordersStore.add(booking);
    stored = true;
  } catch (error) {
    console.error('[booking] не удалось сохранить заявку:', error.message);
    if (!transporter) throw httpError(500, 'Не удалось сохранить заявку. Позвоните нам: +7 (926) 216-34-29.');
  }

  let emailSent = false;
  if (transporter) {
    emailSent = await sendEmail(mail);
    if (emailSent && stored) {
      booking.emailSent = true;
      try { await ordersStore.update(booking.id, { emailSent: true }); } catch (error) {
        console.error('[booking] не удалось отметить отправку письма:', error.message);
      }
    }
  }

  const delivery = emailSent ? 'email' : 'saved';
  console.log('[booking] ' + booking.id + ' · ' + booking.customer.name + ' · ' + booking.customer.car + ' · доставка: ' + delivery + ' · сохранено: ' + (stored ? 'да' : 'нет'));
  return { ok: true, id: booking.id, delivery, emailConfigured: emailReady };
}

/* ---------- HTTP ---------- */

function sendJson(res, status, data, extraHeaders) {
  const headers = Object.assign({
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff'
  }, extraHeaders || {});
  res.writeHead(status, headers);
  res.end(JSON.stringify(data));
}

function sendAdminError(res, status, message, extraHeaders) {
  sendJson(res, status, { ok: false, error: message }, Object.assign({}, ADMIN_HEADERS, extraHeaders || {}));
}

function readJson(req, limit) {
  return new Promise((resolve, reject) => {
    const max = limit || BODY_LIMIT;
    let size = 0;
    let tooBig = false;
    const chunks = [];
    req.on('data', (chunk) => {
      size += chunk.length;
      if (size > max) { tooBig = true; return; }
      chunks.push(chunk);
    });
    req.on('end', () => {
      if (tooBig) { reject(httpError(413, 'Слишком большой запрос.')); return; }
      try {
        const text = Buffer.concat(chunks).toString('utf8');
        const data = text ? JSON.parse(text) : {};
        if (!data || typeof data !== 'object' || Array.isArray(data)) throw new Error('bad json');
        resolve(data);
      } catch (error) {
        reject(httpError(400, 'Некорректный формат данных.'));
      }
    });
    req.on('error', () => reject(httpError(400, 'Не удалось прочитать запрос.')));
  });
}

const hits = new Map();
function isRateLimited(ip) {
  const now = Date.now();
  const list = (hits.get(ip) || []).filter((time) => now - time < RATE_WINDOW_MS);
  if (list.length >= RATE_LIMIT) { hits.set(ip, list); return true; }
  list.push(now);
  hits.set(ip, list);
  if (hits.size > 5000) {
    for (const [key, times] of hits) {
      if (!times.length || now - times[times.length - 1] > RATE_WINDOW_MS) hits.delete(key);
    }
  }
  return false;
}

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.jpg': 'image/jpeg',
  '.jpeg': 'image/jpeg',
  '.png': 'image/png',
  '.webp': 'image/webp',
  '.ico': 'image/x-icon',
  '.woff2': 'font/woff2',
  '.txt': 'text/plain; charset=utf-8'
};

const PAGES = new Set(['/index.html', '/prices.html', '/cart.html', '/booking.html']);
const ASSETS_ROOT = path.resolve(ROOT, 'assets');

async function serveStatic(req, res, pathname) {
  if (req.method !== 'GET' && req.method !== 'HEAD') {
    res.writeHead(405, { 'Content-Type': 'text/plain; charset=utf-8', Allow: 'GET, HEAD' });
    res.end('Метод не поддерживается');
    return;
  }

  let rel = null;
  if (pathname === '/') rel = 'index.html';
  else if (PAGES.has(pathname)) rel = pathname.slice(1);
  else if (pathname === '/favicon.ico') {
    res.writeHead(302, { Location: '/assets/img/favicon.svg' });
    res.end();
    return;
  } else if (pathname.startsWith('/assets/')) rel = pathname.slice(1);

  if (!rel || rel.includes('\0')) { notFound(res); return; }

  const full = path.resolve(ROOT, rel);
  const allowed = rel.startsWith('assets/')
    ? full.startsWith(ASSETS_ROOT + path.sep)
    : full === path.resolve(ROOT, rel);
  if (!allowed) { notFound(res); return; }

  let stat;
  try { stat = await fsp.stat(full); } catch (error) { stat = null; }
  if (!stat || !stat.isFile()) { notFound(res); return; }

  const ext = path.extname(full).toLowerCase();
  const type = MIME[ext] || 'application/octet-stream';
  const isAsset = rel.startsWith('assets/');
  const longCache = isAsset && /\.(jpg|jpeg|png|webp|svg|woff2|ico)$/i.test(full);
  const headers = {
    'Content-Type': type,
    'Content-Length': stat.size,
    'Cache-Control': longCache ? 'public, max-age=86400' : 'no-cache',
    'X-Content-Type-Options': 'nosniff',
    'Referrer-Policy': 'strict-origin-when-cross-origin',
    'X-Frame-Options': 'SAMEORIGIN'
  };
  if (ext === '.html') {
    headers['Content-Security-Policy'] = "default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; font-src 'self'; connect-src 'self' https:; base-uri 'self'; form-action 'self'; frame-ancestors 'self'";
  }
  res.writeHead(200, headers);
  if (req.method === 'HEAD') { res.end(); return; }
  fs.createReadStream(full).on('error', () => { res.destroy(); }).pipe(res);
}

function notFound(res) {
  const body = '<!DOCTYPE html><html lang="ru"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>Страница не найдена — Премио</title>' +
    '<style>body{margin:0;min-height:100vh;display:grid;place-items:center;background:#0E1114;color:#E9EDF0;font-family:Consolas,monospace;text-align:center;padding:24px}' +
    'a{color:#E0C341}h1{font-size:clamp(28px,6vw,56px);margin:0 0 12px}p{color:#99A6B0;line-height:1.6;margin:0 0 20px}</style></head>' +
    '<body><div><h1>404</h1><p>Такой страницы нет. Возможно, ссылка устарела.</p><a href="/">На главную</a></div></body></html>';
  res.writeHead(404, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
  res.end(body);
}

/* ---------- Публичный каталог ---------- */

function catalogScriptBody() {
  const items = catalogStore.getItems();
  const json = JSON.stringify(items)
    .replace(/</g, '\\u003c')
    .replace(/\u2028/g, '\\u2028')
    .replace(/\u2029/g, '\\u2029');
  return '/* Каталог «Премио» с сервера. Обновляется через админ-панель. */\n' +
    'window.PREMIO_CATALOG = ' + json + ';\n' +
    'window.PREMIO_CATALOG_UPDATED = ' + JSON.stringify(catalogStore.getUpdatedAt()) + ';\n';
}

function sendCatalogScript(req, res) {
  const body = catalogScriptBody();
  res.writeHead(200, {
    'Content-Type': 'text/javascript; charset=utf-8',
    'Content-Length': Buffer.byteLength(body),
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff'
  });
  res.end(req.method === 'HEAD' ? undefined : body);
}

/* ---------- Админ-панель ---------- */

function parseCookies(header) {
  const out = {};
  String(header || '').split(';').forEach((part) => {
    const eq = part.indexOf('=');
    if (eq < 0) return;
    const key = part.slice(0, eq).trim();
    if (!key) return;
    let value = part.slice(eq + 1).trim();
    try { value = decodeURIComponent(value); } catch (error) { /* оставляем как есть */ }
    if (!(key in out)) out[key] = value;
  });
  return out;
}

function adminToken(req) {
  return parseCookies(req.headers.cookie)[ADMIN_COOKIE] || '';
}

function isSecureRequest(req) {
  const proto = String(req.headers['x-forwarded-proto'] || '').split(',')[0].trim().toLowerCase();
  return proto === 'https' || Boolean(req.socket.encrypted);
}

function adminCookie(req, token, maxAgeSec) {
  return ADMIN_COOKIE + '=' + encodeURIComponent(token) +
    '; Path=' + ADMIN_PATH +
    '; HttpOnly; SameSite=Strict; Max-Age=' + maxAgeSec +
    (isSecureRequest(req) ? '; Secure' : '');
}

function sameOrigin(req) {
  const host = String(req.headers.host || '').toLowerCase();
  if (!host) return false;
  const source = req.headers.origin || req.headers.referer;
  if (!source) return false;
  try {
    return new URL(String(source)).host.toLowerCase() === host;
  } catch (error) {
    return false;
  }
}

function isJsonRequest(req) {
  return /^application\/json\b/i.test(String(req.headers['content-type'] || ''));
}

function adminMethodNotAllowed(res, allow) {
  sendAdminError(res, 405, 'Метод не поддерживается.', { Allow: allow });
}

function requireAuth(req, res) {
  const session = admin.getSession(adminToken(req));
  if (!session) {
    sendAdminError(res, 401, 'Требуется вход в панель.');
    return null;
  }
  return session;
}

function requireAuthAndCsrf(req, res) {
  const session = requireAuth(req, res);
  if (!session) return null;
  if (!sameOrigin(req)) {
    sendAdminError(res, 403, 'Запрос отклонён: неверный источник.');
    return null;
  }
  if (!admin.csrfMatches(session, req.headers['x-csrf-token'])) {
    sendAdminError(res, 403, 'Сессия устарела. Обновите страницу и войдите снова.');
    return null;
  }
  return session;
}

const ADMIN_FILES = path.resolve(ROOT, 'admin');

async function serveAdminFile(req, res, name, type) {
  if (req.method !== 'GET' && req.method !== 'HEAD') {
    res.writeHead(405, { 'Content-Type': 'text/plain; charset=utf-8', Allow: 'GET, HEAD' });
    res.end('Метод не поддерживается');
    return;
  }
  const full = path.resolve(ADMIN_FILES, name);
  if (!full.startsWith(ADMIN_FILES + path.sep)) { notFound(res); return; }
  let stat;
  try { stat = await fsp.stat(full); } catch (error) { stat = null; }
  if (!stat || !stat.isFile()) { notFound(res); return; }

  const headers = {
    'Content-Type': type,
    'Content-Length': stat.size,
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff',
    'X-Frame-Options': 'DENY',
    'X-Robots-Tag': 'noindex, nofollow, noarchive',
    'Referrer-Policy': 'no-referrer'
  };
  if (name.endsWith('.html')) {
    headers['Content-Security-Policy'] = "default-src 'self'; script-src 'self'; style-src 'self'; img-src 'self' data:; font-src 'self'; connect-src 'self'; base-uri 'none'; form-action 'self'; frame-ancestors 'none'";
  }
  res.writeHead(200, headers);
  if (req.method === 'HEAD') { res.end(); return; }
  fs.createReadStream(full).on('error', () => { res.destroy(); }).pipe(res);
}

async function handleAdminLogin(req, res) {
  if (req.method !== 'POST') { adminMethodNotAllowed(res, 'POST'); return; }
  if (!sameOrigin(req)) { sendAdminError(res, 403, 'Запрос отклонён: неверный источник.'); return; }
  if (!isJsonRequest(req)) { sendAdminError(res, 415, 'Ожидается JSON.'); return; }
  if (!admin.isConfigured()) {
    sendAdminError(res, 503, 'Панель не настроена. На сервере выполните: npm run admin:setup');
    return;
  }

  const ip = clientIp(req);
  const blocked = admin.loginBlockedMs(ip);
  if (blocked > 0) {
    sendAdminError(res, 429, 'Слишком много неудачных попыток. Попробуйте через ' + Math.ceil(blocked / 60000) + ' мин.', {
      'Retry-After': String(Math.ceil(blocked / 1000))
    });
    return;
  }

  let body;
  try { body = await readJson(req, 4096); } catch (error) {
    sendAdminError(res, error.status || 400, error.message);
    return;
  }

  const password = typeof body.password === 'string' ? body.password : '';
  if (!password) {
    await sleep(200);
    sendAdminError(res, 400, 'Введите пароль.');
    return;
  }
  if (password.length > 200) {
    await sleep(200);
    sendAdminError(res, 400, 'Слишком длинный пароль.');
    return;
  }

  const ok = await admin.checkPassword(password);
  if (!ok) {
    admin.recordLoginFailure(ip);
    await sleep(400);
    const left = admin.loginBlockedMs(ip);
    if (left > 0) {
      sendAdminError(res, 429, 'Слишком много неудачных попыток. Вход заблокирован на ' + Math.ceil(left / 60000) + ' мин.', {
        'Retry-After': String(Math.ceil(left / 1000))
      });
      return;
    }
    sendAdminError(res, 401, 'Неверный пароль.');
    return;
  }

  admin.clearLoginFailures(ip);
  admin.destroySession(adminToken(req));
  const session = admin.createSession();
  const maxAge = Math.floor(SESSION_TTL_MS / 1000);
  sendJson(res, 200, {
    ok: true,
    csrfToken: session.csrfToken,
    expiresAt: session.expiresAt
  }, Object.assign({}, ADMIN_HEADERS, { 'Set-Cookie': adminCookie(req, session.token, maxAge) }));
}

async function handleAdminCatalog(req, res) {
  if (req.method === 'GET' || req.method === 'HEAD') {
    const session = requireAuth(req, res);
    if (!session) return;
    sendJson(res, 200, {
      ok: true,
      items: catalogStore.getItems(),
      updatedAt: catalogStore.getUpdatedAt()
    }, ADMIN_HEADERS);
    return;
  }
  if (req.method !== 'PUT') { adminMethodNotAllowed(res, 'GET, PUT'); return; }
  const session = requireAuthAndCsrf(req, res);
  if (!session) return;
  if (!isJsonRequest(req)) { sendAdminError(res, 415, 'Ожидается JSON.'); return; }

  let body;
  try { body = await readJson(req, ADMIN_BODY_LIMIT); } catch (error) {
    sendAdminError(res, error.status || 400, error.message);
    return;
  }

  const result = await catalogStore.save(body.items, body.baseUpdatedAt);
  console.log('[admin] каталог сохранён: ' + result.items.length + ' поз., ' + new Date(result.updatedAt).toLocaleString('ru-RU'));
  sendJson(res, 200, { ok: true, items: result.items, updatedAt: result.updatedAt }, ADMIN_HEADERS);
}

function detectImageExt(buffer) {
  if (buffer.length >= 3 && buffer[0] === 0xFF && buffer[1] === 0xD8 && buffer[2] === 0xFF) return 'jpg';
  if (buffer.length >= 8 && buffer[0] === 0x89 && buffer[1] === 0x50 && buffer[2] === 0x4E && buffer[3] === 0x47 &&
      buffer[4] === 0x0D && buffer[5] === 0x0A && buffer[6] === 0x1A && buffer[7] === 0x0A) return 'png';
  if (buffer.length >= 12 && buffer.toString('ascii', 0, 4) === 'RIFF' && buffer.toString('ascii', 8, 12) === 'WEBP') return 'webp';
  return '';
}

async function handleAdminUpload(req, res) {
  if (req.method !== 'POST') { adminMethodNotAllowed(res, 'POST'); return; }
  const session = requireAuthAndCsrf(req, res);
  if (!session) return;
  if (!isJsonRequest(req)) { sendAdminError(res, 415, 'Ожидается JSON.'); return; }

  let body;
  try { body = await readJson(req, 6 * 1024 * 1024); } catch (error) {
    sendAdminError(res, error.status || 400, error.message);
    return;
  }

  const dataUrl = typeof body.data === 'string' ? body.data : '';
  const match = /^data:image\/(?:jpeg|png|webp);base64,([A-Za-z0-9+/=\s]+)$/.exec(dataUrl);
  if (!match) { sendAdminError(res, 400, 'Поддерживаются только изображения JPG, PNG и WebP.'); return; }

  const buffer = Buffer.from(match[1].replace(/\s+/g, ''), 'base64');
  if (!buffer.length) { sendAdminError(res, 400, 'Пустой файл изображения.'); return; }
  if (buffer.length > 4 * 1024 * 1024) { sendAdminError(res, 413, 'Фото больше 4 МБ — сожмите его или выберите файл поменьше.'); return; }

  const ext = detectImageExt(buffer);
  if (!ext) { sendAdminError(res, 400, 'Файл не похож на изображение JPG, PNG или WebP.'); return; }

  const name = crypto.randomBytes(12).toString('hex') + '.' + ext;
  const dir = path.join(ROOT, 'assets', 'img', 'uploads');
  try {
    await fsp.mkdir(dir, { recursive: true });
    await fsp.writeFile(path.join(dir, name), buffer, { flag: 'wx' });
  } catch (error) {
    console.error('[admin] не удалось сохранить фото:', error.message);
    throw httpError(500, 'Не удалось сохранить фото на сервере. Попробуйте ещё раз.');
  }

  console.log('[admin] загружено фото: assets/img/uploads/' + name + ' (' + Math.round(buffer.length / 1024) + ' КБ)');
  sendJson(res, 200, { ok: true, path: 'assets/img/uploads/' + name }, ADMIN_HEADERS);
}

async function handleAdminPassword(req, res) {
  if (req.method !== 'POST') { adminMethodNotAllowed(res, 'POST'); return; }
  const session = requireAuthAndCsrf(req, res);
  if (!session) return;
  if (!isJsonRequest(req)) { sendAdminError(res, 415, 'Ожидается JSON.'); return; }

  let body;
  try { body = await readJson(req, 4096); } catch (error) {
    sendAdminError(res, error.status || 400, error.message);
    return;
  }

  const result = await admin.changePassword(body.currentPassword, body.newPassword);
  console.log('[admin] пароль администратора изменён; все сессии завершены.');
  sendJson(res, 200, { ok: true, relogin: true, updatedAt: result.updatedAt }, Object.assign({}, ADMIN_HEADERS, {
    'Set-Cookie': adminCookie(req, '', 0)
  }));
}

async function routeAdmin(req, res, pathname) {
  if (pathname === ADMIN_PATH) {
    if (req.method !== 'GET' && req.method !== 'HEAD') { adminMethodNotAllowed(res, 'GET, HEAD'); return; }
    res.writeHead(302, { Location: ADMIN_PATH + '/', 'Cache-Control': 'no-store', 'X-Robots-Tag': 'noindex, nofollow, noarchive' });
    res.end();
    return;
  }

  const sub = pathname.slice(ADMIN_PATH.length);

  if (sub === '/' || sub === '/index.html') {
    await serveAdminFile(req, res, 'index.html', 'text/html; charset=utf-8');
    return;
  }
  if (sub === '/assets/admin.css') {
    await serveAdminFile(req, res, 'admin.css', 'text/css; charset=utf-8');
    return;
  }
  if (sub === '/assets/admin.js') {
    await serveAdminFile(req, res, 'admin.js', 'text/javascript; charset=utf-8');
    return;
  }

  if (sub === '/api/session') {
    if (req.method !== 'GET' && req.method !== 'HEAD') { adminMethodNotAllowed(res, 'GET, HEAD'); return; }
    const session = admin.getSession(adminToken(req));
    if (!session) {
      sendJson(res, 200, { ok: true, authenticated: false, configured: admin.isConfigured() }, ADMIN_HEADERS);
      return;
    }
    sendJson(res, 200, {
      ok: true,
      authenticated: true,
      configured: true,
      csrfToken: session.csrfToken,
      expiresAt: session.expiresAt,
      categories: DATA.categories,
      items: catalogStore.getItems(),
      updatedAt: catalogStore.getUpdatedAt()
    }, ADMIN_HEADERS);
    return;
  }

  if (sub === '/api/login') {
    await handleAdminLogin(req, res);
    return;
  }

  if (sub === '/api/logout') {
    if (req.method !== 'POST') { adminMethodNotAllowed(res, 'POST'); return; }
    const session = requireAuthAndCsrf(req, res);
    if (!session) return;
    admin.destroySession(adminToken(req));
    sendJson(res, 200, { ok: true }, Object.assign({}, ADMIN_HEADERS, {
      'Set-Cookie': adminCookie(req, '', 0)
    }));
    return;
  }

  if (sub === '/api/catalog') {
    await handleAdminCatalog(req, res);
    return;
  }

  if (sub === '/api/upload') {
    await handleAdminUpload(req, res);
    return;
  }

  if (sub === '/api/password') {
    await handleAdminPassword(req, res);
    return;
  }

  if (sub.startsWith('/api/')) {
    sendAdminError(res, 404, 'Не найдено.');
    return;
  }

  notFound(res);
}

async function handleAdmin(req, res, pathname) {
  try {
    await routeAdmin(req, res, pathname);
  } catch (error) {
    const status = error.status || 500;
    if (status >= 500) console.error('[admin] ошибка:', error);
    if (!res.headersSent) {
      sendAdminError(res, status, status >= 500 && !error.status ? 'Внутренняя ошибка сервера. Попробуйте ещё раз.' : error.message);
    } else {
      res.destroy();
    }
  }
}

/* ---------- Маршрутизация ---------- */

const server = http.createServer(async (req, res) => {
  let pathname = '/';
  try {
    const url = new URL(req.url, 'http://localhost');
    pathname = decodeURIComponent(url.pathname);
  } catch (error) {
    sendJson(res, 400, { ok: false, error: 'Некорректный адрес.' });
    return;
  }

  if (ADMIN_PATH && (pathname === ADMIN_PATH || pathname.startsWith(ADMIN_PATH + '/'))) {
    await handleAdmin(req, res, pathname);
    return;
  }

  if (pathname.startsWith('/api/')) {
    try {
      if (pathname === '/api/health') {
        if (req.method !== 'GET' && req.method !== 'HEAD') { sendJson(res, 405, { ok: false, error: 'Метод не поддерживается.' }); return; }
        sendJson(res, 200, { ok: true, email: emailReady, emailConfigured: emailReady, catalogUpdatedAt: catalogStore.getUpdatedAt() });
        return;
      }

      if (pathname === '/api/catalog') {
        if (req.method !== 'GET' && req.method !== 'HEAD') { sendJson(res, 405, { ok: false, error: 'Метод не поддерживается.' }); return; }
        const payload = JSON.stringify({ ok: true, updatedAt: catalogStore.getUpdatedAt(), categories: DATA.categories, catalog: catalogStore.getItems() });
        res.writeHead(200, {
          'Content-Type': 'application/json; charset=utf-8',
          'Cache-Control': 'no-store',
          'X-Content-Type-Options': 'nosniff'
        });
        res.end(req.method === 'HEAD' ? undefined : payload);
        return;
      }

      if (pathname === '/api/catalog.js') {
        if (req.method !== 'GET' && req.method !== 'HEAD') { sendJson(res, 405, { ok: false, error: 'Метод не поддерживается.' }); return; }
        sendCatalogScript(req, res);
        return;
      }

      if (pathname === '/api/order' || pathname === '/api/booking') {
        if (req.method !== 'POST') { sendJson(res, 405, { ok: false, error: 'Метод не поддерживается.' }); return; }

        if (!isJsonRequest(req)) {
          sendJson(res, 415, { ok: false, error: 'Ожидается JSON.' });
          return;
        }

        const ip = clientIp(req);
        if (isRateLimited(ip)) {
          sendJson(res, 429, { ok: false, error: 'Слишком много заявок подряд. Подождите пару минут или позвоните: +7 (926) 216-34-29.' });
          return;
        }

        let body;
        try { body = await readJson(req); } catch (error) { sendJson(res, error.status || 400, { ok: false, error: error.message }); return; }

        const result = pathname === '/api/order' ? await processOrder(body, body.page) : await processBooking(body);
        sendJson(res, 200, result);
        return;
      }

      sendJson(res, 404, { ok: false, error: 'Не найдено.' });
    } catch (error) {
      const status = error.status || 500;
      if (status >= 500) console.error('[api] ошибка:', error);
      sendJson(res, status, { ok: false, error: status >= 500 && !error.status ? 'Внутренняя ошибка сервера. Позвоните нам: +7 (926) 216-34-29.' : error.message });
    }
    return;
  }

  try {
    await serveStatic(req, res, pathname);
  } catch (error) {
    console.error('[static] ошибка:', error.message);
    if (!res.headersSent) { res.writeHead(500, { 'Content-Type': 'text/plain; charset=utf-8' }); res.end('Ошибка сервера'); } else { res.destroy(); }
  }
});

server.on('error', (error) => {
  if (error.code === 'EADDRINUSE') {
    console.error('Порт ' + PORT + ' уже занят. Измените PORT в файле .env или остановите другой процесс.');
  } else {
    console.error('Ошибка сервера:', error.message);
  }
  process.exit(1);
});

function scheduleCleanup() {
  const timer = setInterval(() => {
    ordersStore.cleanup()
      .then((removed) => { if (removed) console.log('[orders] удалено записей старше ' + RETENTION_DAYS + ' дн.: ' + removed); })
      .catch((error) => console.error('[orders] ошибка плановой очистки:', error.message));
  }, DAY_MS);
  timer.unref();
  return timer;
}

async function start() {
  catalogStore = createCatalogStore({ root: ROOT, dataDir: DATA_DIR, seed: DATA });
  await catalogStore.init();

  ordersStore = createOrdersStore({
    dataDir: DATA_DIR,
    legacyDir: LEGACY_ORDERS_DIR,
    retentionDays: RETENTION_DAYS
  });
  const orderInfo = await ordersStore.init();

  admin = createAdmin({ dataDir: DATA_DIR, env: process.env });
  await admin.init();

  scheduleCleanup();

  server.listen(PORT, HOST, () => {
    console.log('«Премио»: сайт запущен на http://localhost:' + PORT);
    console.log('  Каталог: ' + catalogStore.getItems().length + ' поз. (data/catalog.json)');
    console.log('  Заказы: ' + (emailReady ? 'уходят на почту ' + ORDER_EMAIL : 'только сохраняются, SMTP не настроен') + ' · data/orders.json · хранение ' + RETENTION_DAYS + ' дн.');
    if (orderInfo.migrated) console.log('  Перенесено старых файлов заказов в data/orders.json: ' + orderInfo.migrated);
    if (orderInfo.skipped) console.warn('  Пропущено старых файлов заказов (не удалены): ' + orderInfo.skipped);
    if (orderInfo.removed) console.log('  Удалено записей старше срока хранения: ' + orderInfo.removed);
    if (ADMIN_PATH) {
      console.log('  Админ-панель: включена (путь задан в ADMIN_PATH) · ' + (admin.isConfigured() ? 'пароль установлен' : 'пароль НЕ установлен'));
    } else {
      console.warn('  Админ-панель отключена: задайте ADMIN_PATH в .env (минимум 6 символов, латиница/цифры/дефис).');
    }
    if (!nodemailer && ORDER_EMAIL && SMTP_HOST) console.warn('  Внимание: nodemailer не установлен. Выполните npm install.');
    if (!ORDER_EMAIL) console.warn('  Внимание: ORDER_EMAIL не задан в .env — письма отправляться не будут.');
    if (emailReady && SMTP_FROM && !SMTP_FROM.includes('@')) {
      console.warn('  Внимание: SMTP_FROM не содержит адрес почты — почтовый сервер отклонит письмо (нужно: Название <ящик@домен>).');
    }
  });
}

start().catch((error) => {
  console.error('Не удалось запустить сервер:', error);
  process.exit(1);
});
