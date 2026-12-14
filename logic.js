/* Onot calendar logic: Hebrew calendar + veset / 5 & 7 calculations.
   Days are "RD" numbers (Rata Die: 1 = 1 Jan 0001 Gregorian).
   An onah is { d: RD of the Hebrew day, o: 0 night | 1 day }.
   The night (o=0) of Hebrew day d is the evening BEFORE civil date d. */
(function (root) {
  'use strict';
  var EPOCH = -1373427;

  function leap(y) { return ((7 * y + 1) % 19) < 7; }
  function lastMonth(y) { return leap(y) ? 13 : 12; }
  var elapsedCache = {};
  function elapsed(y) {
    if (elapsedCache[y] !== undefined) return elapsedCache[y];
    var m = Math.floor((235 * y - 234) / 19);
    var parts = 12084 + 13753 * m;
    var day = 29 * m + Math.floor(parts / 25920);
    var r = ((3 * (day + 1)) % 7 < 3) ? day + 1 : day;
    elapsedCache[y] = r;
    return r;
  }
  function correction(y) {
    var a = elapsed(y - 1), b = elapsed(y), c = elapsed(y + 1);
    if (c - b === 356) return 2;
    if (b - a === 382) return 1;
    return 0;
  }
  function newYear(y) { return EPOCH + elapsed(y) + correction(y); }
  function daysInYear(y) { return newYear(y + 1) - newYear(y); }
  function monthLength(m, y) {
    if (m === 2 || m === 4 || m === 6 || m === 10 || m === 13) return 29;
    if (m === 12 && !leap(y)) return 29;
    var n = daysInYear(y) % 10;
    if (m === 8 && n !== 5) return 29;
    if (m === 9 && n === 3) return 29;
    return 30;
  }
  function fromHebrew(y, m, d) {
    var r = newYear(y) + d - 1, i;
    if (m < 7) {
      for (i = 7; i <= lastMonth(y); i++) r += monthLength(i, y);
      for (i = 1; i < m; i++) r += monthLength(i, y);
    } else {
      for (i = 7; i < m; i++) r += monthLength(i, y);
    }
    return r;
  }
  function toHebrew(rd) {
    var approx = Math.floor((rd - EPOCH) / (35975351 / 98496)) + 1;
    var y = approx - 1;
    while (newYear(y + 1) <= rd) y++;
    var m = rd < fromHebrew(y, 1, 1) ? 7 : 1;
    while (rd > fromHebrew(y, m, monthLength(m, y))) m++;
    return { y: y, m: m, d: rd - fromHebrew(y, m, 1) + 1 };
  }
  function nextMonth(y, m) {
    if (m === 6) return { y: y + 1, m: 7 };
    if (m === lastMonth(y)) return { y: y, m: 1 };
    return { y: y, m: m + 1 };
  }
  function prevMonth(y, m) {
    if (m === 7) return { y: y - 1, m: 6 };
    if (m === 1) return { y: y, m: lastMonth(y) };
    return { y: y, m: m - 1 };
  }
  function monthName(m, y) {
    var names = ['', 'Nisan', 'Iyar', 'Sivan', 'Tammuz', 'Av', 'Elul', 'Tishrei',
      'Cheshvan', 'Kislev', 'Teves', 'Shevat', 'Adar', 'Adar II'];
    if (m === 12 && leap(y)) return 'Adar I';
    return names[m];
  }
  var HEB_MONTHS = ['', 'ניסן', 'אייר', 'סיון', 'תמוז', 'אב', 'אלול', 'תשרי',
    'חשון', 'כסלו', 'טבת', 'שבט', 'אדר', 'אדר ב׳'];
  function monthNameHe(m, y) { return (m === 12 && leap(y)) ? 'אדר א׳' : HEB_MONTHS[m]; }
  function hebNum(n) {
    var ones = ['', 'א', 'ב', 'ג', 'ד', 'ה', 'ו', 'ז', 'ח', 'ט'];
    var tens = ['', 'י', 'כ', 'ל', 'מ', 'נ', 'ס', 'ע', 'פ', 'צ'];
    var hund = ['', 'ק', 'ר', 'ש', 'ת', 'תק', 'תר', 'תש', 'תת', 'תתק'];
    n = n % 1000;
    var s = hund[Math.floor(n / 100)];
    var rest = n % 100;
    if (rest === 15) s += 'טו';
    else if (rest === 16) s += 'טז';
    else s += tens[Math.floor(rest / 10)] + ones[rest % 10];
    if (s.length === 1) return s + '׳';
    return s.slice(0, -1) + '״' + s.slice(-1);
  }

  // Gregorian <-> RD
  var RD_1970 = 719163;
  function rdFromDate(dt) { // local date
    return Math.floor(Date.UTC(dt.getFullYear(), dt.getMonth(), dt.getDate()) / 86400000) + RD_1970;
  }
  function dateFromRd(rd) { // returns a UTC Date object
    return new Date((rd - RD_1970) * 86400000);
  }
  function weekday(rd) { return ((rd % 7) + 7) % 7; } // 0 = Sunday

  /* -------- halachic calculations -------- */
  function idx(on) { return on.d * 2 + on.o; }
  function fromIdx(i) { return { d: Math.floor(i / 2), o: i % 2 }; }

  // periods: [{ id, d, o, hefsek: {d, clean}|null, attempts: [{d, clean}] }]
  // returns sorted copy
  function sorted(periods) {
    return periods.slice().sort(function (a, b) { return idx(a) - idx(b); });
  }

  // Vesetos that come from one period, given the previous one (may be null).
  function vesetosFor(p, prev) {
    var out = [];
    // Onah beinonit: day 30 and day 31 (start day = day 1), full 24 hours.
    [29, 30].forEach(function (k) {
      var n = k + 1;
      out.push({ d: p.d + k, o: 0, type: 'OB', label: 'Onah Beinonit (day ' + n + ')', from: p.id });
      out.push({ d: p.d + k, o: 1, type: 'OB', label: 'Onah Beinonit (day ' + n + ')', from: p.id });
    });
    // Yom hachodesh: same Hebrew date next month, same onah.
    var h = toHebrew(p.d);
    var nm = nextMonth(h.y, h.m);
    if (h.d <= monthLength(nm.m, nm.y)) {
      out.push({ d: fromHebrew(nm.y, nm.m, h.d), o: p.o, type: 'YH', label: 'Yom HaChodesh', from: p.id });
    } else {
      out.push({ d: null, o: p.o, type: 'YH', label: 'Yom HaChodesh', from: p.id,
        note: monthName(nm.m, nm.y) + ' has no 30th day; ask your rav' });
    }
    // Haflaga: same interval again (counted start-to-start, both days inclusive), same onah.
    // gaps = all intervals so far, oldest first (gap = days between starts; interval = gap + 1).
    // An earlier haflaga stays in effect until a LONGER interval comes after it
    // (then she passed that day without seeing, so it is uprooted).
    var gaps = Array.isArray(prev) ? prev : (prev ? [p.d - prev.d] : []);
    var active = [], maxAfter = -1;
    for (var i = gaps.length - 1; i >= 0; i--) {
      var g = gaps[i];
      if (g > 0 && g >= maxAfter && active.indexOf(g) < 0) active.push(g);
      if (g > maxAfter) maxAfter = g;
    }
    var latest = gaps[gaps.length - 1];
    active.forEach(function (g) {
      out.push({ d: p.d + g, o: p.o, type: 'HF', from: p.id, older: g !== latest,
        label: 'Haflaga (' + (g + 1) + ' days' + (g !== latest ? ', earlier one still in effect' : '') + ')' });
    });
    return out;
  }

  // All vesetos to observe. Onah beinonit comes only from the latest period.
  // Yom hachodesh / haflaga of an earlier period are kept if they fall at or after
  // the next period's start (they were still pending and not yet uprooted).
  function allVesetos(periods, opts) {
    var ps = sorted(periods), res = [];
    for (var i = 0; i < ps.length; i++) {
      var p = ps[i], next = ps[i + 1] || null, gaps = [];
      for (var j = 1; j <= i; j++) gaps.push(ps[j].d - ps[j - 1].d);
      vesetosFor(p, gaps).forEach(function (v) {
        if (!next) { res.push(v); return; }
        if (v.type === 'OB' || v.d === null) return;
        if (idx(v) >= idx(next)) res.push(Object.assign({}, v, { prior: true }));
      });
    }
    if (opts && opts.ohrZarua) {
      // Ohr Zarua: also keep the onah right before each veset onah.
      // Onah beinonit (24h): only when she saw at night -> the daytime of day 29.
      var have = {}, extra = [];
      res.forEach(function (v) { if (v.d !== null) have[idx(v)] = 1; });
      var seen = {};
      res.forEach(function (v) {
        if (v.d === null) return;
        var before;
        if (v.type === 'OB') {
          var src = ps.filter(function (x) { return x.id === v.from; })[0];
          if (!src || src.o !== 0 || v.d !== src.d + 29 || v.o !== 0) return;
          before = { d: v.d - 1, o: 1 };
        } else before = fromIdx(idx(v) - 1);
        var k = idx(before);
        if (have[k] || seen[k + v.type]) return;
        seen[k + v.type] = 1;
        extra.push({ d: before.d, o: before.o, type: 'OZ', label: 'Ohr Zarua (before ' + (v.type === 'OB' ? 'Onah Beinonit' : v.label.replace(/ \(.*\)/, '')) + ')', from: v.from, prior: v.prior });
      });
      res = res.concat(extra);
    }
    return res;
  }

  // Status of each period: days of bleeding, earliest hefsek, clean days, mikvah night.
  function cycleInfo(p, next) {
    var info = { earliestHefsek: p.d + 4 };
    var limit = next ? next.d : Infinity;
    if (p.hefsek && p.hefsek.clean) {
      info.hefsek = p.hefsek.d;
      info.clean = [];
      for (var k = 1; k <= 7; k++) {
        if (p.hefsek.d + k >= limit) break;
        info.clean.push(p.hefsek.d + k);
      }
      if (info.clean.length === 7) info.mikvah = { d: p.hefsek.d + 8, o: 0 };
      if (p.broken) info.broken = p.broken;
    }
    return info;
  }

  /* Sunset (shkia) for a civil date, as a JS timestamp. NOAA almanac method, zenith 90°50'.
     lat/lon in degrees (west = negative). Accurate to about a minute. */
  function sunTime(rd, lat, lon, rise, zen) {
    var g = dateFromRd(rd), y = g.getUTCFullYear(), m = g.getUTCMonth(), d = g.getUTCDate();
    var rad = Math.PI / 180, N = rd - rdFromDate(new Date(y, 0, 1)) + 1;
    var lngHour = lon / 15, t = N + (((rise ? 6 : 18) - lngHour) / 24);
    var M = 0.9856 * t - 3.289;
    var L = (M + 1.916 * Math.sin(M * rad) + 0.020 * Math.sin(2 * M * rad) + 282.634) % 360; if (L < 0) L += 360;
    var RA = Math.atan(0.91764 * Math.tan(L * rad)) / rad; RA = (RA + 360) % 360;
    RA += Math.floor(L / 90) * 90 - Math.floor(RA / 90) * 90; RA /= 15;
    var sinDec = 0.39782 * Math.sin(L * rad), cosDec = Math.cos(Math.asin(sinDec));
    var cosH = (Math.cos(zen * rad) - sinDec * Math.sin(lat * rad)) / (cosDec * Math.cos(lat * rad));
    if (cosH > 1 || cosH < -1) return null;
    var H = (rise ? 360 - Math.acos(cosH) / rad : Math.acos(cosH) / rad) / 15;
    var UT = ((H + RA - 0.06571 * t - 6.622 - lngHour) % 24 + 24) % 24;
    var ms = Date.UTC(y, m, d) + UT * 3600000;
    var noon = Date.UTC(y, m, d, 12) - lon / 15 * 3600000; // local solar noon
    var lo = rise ? noon - 86400000 : noon;
    while (ms < lo) ms += 86400000;
    while (ms > lo + 86400000) ms -= 86400000;
    return ms;
  }
  function sunset(rd, lat, lon) { return sunTime(rd, lat, lon, false, 90.833); }
  function sunrise(rd, lat, lon) { return sunTime(rd, lat, lon, true, 90.833); }
  function tzeis(rd, lat, lon) { return sunTime(rd, lat, lon, false, 98.5); } // 8.5 degrees

  var api = {
    sunset: sunset, sunrise: sunrise, tzeis: tzeis,
    leap: leap, lastMonth: lastMonth, monthLength: monthLength, fromHebrew: fromHebrew,
    toHebrew: toHebrew, nextMonth: nextMonth, prevMonth: prevMonth, monthName: monthName,
    monthNameHe: monthNameHe, hebNum: hebNum, rdFromDate: rdFromDate, dateFromRd: dateFromRd,
    weekday: weekday, idx: idx, fromIdx: fromIdx, sorted: sorted, vesetosFor: vesetosFor,
    allVesetos: allVesetos, cycleInfo: cycleInfo
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.Onot = api;
})(this);
