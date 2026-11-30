# -*- coding: utf-8 -*-
"""
Battery Cells Analyzer V3 - Developed by Triono 2026
Membaca file ageing battery pack (.CDS), memfilter kondisi UVP (SOC 0%) dan
OVP (SOC 100%), lalu menampilkan diagram batang tegangan 23 cell.

Fitur:
  * Filter UVP/OVP per Cycle (kolom CYCLE dari file), mode SOC atau tegangan cell
  * Capacity Charge / Discharge dan Temperature (Min-Max) per blok step
  * Filter header lengkap: pembacaan dimulai dari header/step yang memuat
    VCELL_1..VCELL_23 (mode penuh: + STRING_VOLT, kapasitas, CTemp)
  * Ekspor CSV dan kirim ke API (JSON)

Revisi III (perbaikan):
  * TOTAL = jumlah tegangan 23 cell. VPACK (STRING_VOLT dari tester) ditampilkan
    terpisah, lengkap dengan SELISIH dan STATUS verifikasi (toleransi bisa diubah).
    Sebelumnya TOTAL diam-diam memakai Vpack sehingga angka UVP bisa salah saat
    pack terputus proteksi.
  * Pemetaan step -> header kini lewat RecordStep.RecordSamp (hash RecordSampDec_<HEX>),
    bukan menebak dari nomor step.
  * Pembacaan data SQLite memakai NumPy (jauh lebih cepat untuk file besar).
  * File dibaca di thread terpisah, jendela tidak membeku saat membuka file besar.
  * Ukuran jendela menyesuaikan layar; tabel punya scrollbar.

Target: Windows, portable (dibuild menjadi satu file .exe dengan PyInstaller).
"""
import json
import math
import os
import re
import shutil
import sqlite3
import struct
import sys
import tempfile
import threading
import urllib.request
from collections import Counter
from datetime import datetime, timedelta
from statistics import mean, median

import numpy as np

N_CELLS = 23
APP_TITLE = "Battery Cells Analyzer V3 - Developed by Triono"
# Tema futuristik (gelap + neon)
BG, PANEL, PANEL2, BORDER = "#0a0f1e", "#111a30", "#17223d", "#26365e"
FG, MUTED, ACC = "#d8e6ff", "#7f92b8", "#00e5ff"
COL_UVP = "#ff3b5c"   # MERAH  -> UVP / SOC 0%
COL_OVP = "#2bff88"   # HIJAU  -> OVP / SOC 100%
COL_TMP = "#ffb454"   # AMBER  -> suhu
AMBER = "#ffb800"     # peringatan verifikasi Vpack
REQUIRE_FULL_HEADER = True   # True: header harus memuat 23 cell + STRING_VOLT + kapasitas + CTemp
CAP_MIN_AH = 0.001    # batas bawah mutlak kapasitas (Ah) agar step dianggap charge/discharge
CAP_REL_MIN = 0.005   # ... dan minimal 0,5% dari kapasitas step terbesar di file (abaikan noise/istirahat)

# Ikon aplikasi tertanam (cadangan bila icon.ico tidak ikut terbundel)
ICON_PNG_B64 = (
    "iVBORw0KGgoAAAANSUhEUgAAAEAAAABACAYAAACqaXHeAAAKRklEQVR42u2baWxc1RXHf+feN88zthPH2TcS9pQkhaQ1UEAFA0Uh"
    "obSqVKIG0vKhSFCkIAEFiUpVQYJWgiCK1DalbGpJiiAVS1toVSgESAlFEAMphCZkqQHH4DjePTOed+/phzfjjIPj2I4TL3AkS5bm"
    "zpt7/ufc/1nuO8JARFUAAwgjUxTwiOjQPvZxtahaRosMYL9BPywuiDgAXv3PRE5ZcBpJ5qFMRTEjxO6KpYEs29hZ8zZfkYb8/g2g"
    "fXmE9KG8QcQDUNt5LjNSVwEXkWa6tOSQtlbwHkTynjeMTi+CjhuPVoRQSgPwAo3RA0xPPN/tEcvzRuwXAKoWEcem+mmcOm01CVaa"
    "t3cTPLoW88pLXmprVTo7FNWR4fIikCoTP3uW+HO+bqIVV+CrTgblT2ypu5GqWbXdOh0SgMLC9ztO54TSx+STtuPCG37s7dNPeslm"
    "rIZJIQzBFHGhDDPtAXgHuRySTasmSrxbuky67rnb6JzJdXzQvpJTxr3YGwjSq9tvba7ihIrnzcuvVyRXXhlJfV2gEyrB2tjtVRkx"
    "1i/2ApHYMN4jzU3oxElR9sEHArfs/Ay70xdzculLBx4H6aE8QM32Scw/6Q2z8Y05yUsvdYClrAxyOUaVBAFk0tCVc9nH11u3rLqB"
    "7XVVLJj5YZ7YfU8ACsg06TrpaL88WXV6JC3NAalScBGjUqyFbBbCMEr/+/VAp0x5lkq5pJjgTfe5Xy6O3Z1nU8bl4Y03O1NfF1Ba"
    "NnqVB3AOkkmkpTkIr7veUc4yPs4tQcQX8oQYgPX5L0xLXWveqcU+tV51QiVEOUa9RBFaMQH73LOYje8qlcGqYvo0qArLxfHKO5XA"
    "EvvHtUg2a7CWMSNiEO9MsPb3ApzHmw0z815gTLcXnPjlxXQx2b7yomqYNHg/dgBQh5akxL660ZOhnLmTzwRgQ3EwH888ac1hamsd"
    "YTjywtzhiAfCENlT501jG5QyD4BqinJ5Zaq0tUJnR8yeYwkANM4PMmloagJhWuETU5QSCerHmOKfyXLjP7M//Bs+5/K5ByAYdIY1"
    "Ulz6MKPVwAAoFBotLXGWNaxVoKBhAsrKDqs4CwakfDoNYYi78AJ0xow4vMjRRkHjyK0R8v427Fs1aKo03t8gQAgGorweeyzZNb/F"
    "Vy8CN8w9AAPkILhvLeFPb8l3p8yAu1P9AEDih4ch2TUP4s9YQOL627E1myGRGPqwaQV8H880hc+V3GUriK5biezdS3jHbeiEyvho"
    "DikA1iAtLbgLL8JXx8qX/PJWNJwYd2H6YS01krfOwdZ4ROMOm7oc0t15188YQ4kQk0AE7D+fIzN3DtGVV5H47a8hkxlwEte/I+Ad"
    "OmM6OMXWbEbDiWhFxaHR1nwGlsvFmzvYmpIkmkyimRyVP/kaZRcfj/ootnYRkGIs2S2f0njTS6gTpPFTZHMNemYVWlGBtLcPOEL1"
    "nwQ1Tz6JBHiH9f6QIchBzB1TJuPnLwCnPbtwqpCwmP/thve3kVg4g4m3nJ73gN7dqXTRLDr/vJ32p3diReLOz1GJAj2AgDYXQRRx"
    "0FgokAJk3Diy69bjF82D7AHLNd6B7Guh5OJlGL8PjTxqom6y71nba8wRodl/OrRooTGfCdlDDoAAXd5zzaRZLCmrxKvvYS8PJMRQ"
    "k+3gzt1bcSfPwp80D/Z5kF60ihw6rQI/bz5sfR6sidf1BoDNk6QexDAd7VBZGf/f3g6lpUMLgABZ9ZxUUsqaWfP69JJLg5m83ljP"
    "M7kubC7C2YBetbIaWzbKDS6nkP3tr9ytt+OWLQFV7F+eJXH3nVBS0ufxGLAHeKBMDDlVjIt6NZRTxRphnMk//lCKFVrag+r2CGQV"
    "Pf54clevgpJ85L72JIJH1yJ79vQJwqBqAZ9X2or0CkDsrYI7WldmSkyGnR3gUvGG0un9BDnkxdAAvfOoFUbGxH9Cv1PjL8rhMaWN"
    "L+po9bNMDgbr2j5PdgcjQY72ywPeQ2kZJAobKj1yeUBGPaExIL0XQ/GVS0Da+5igVPsmhMO5bFWFpCC7dhGsexi3dAl4T/DM35C6"
    "ujgCdL/HcJgAKJASw46uTm6q2843yyfive/xbK+QMIbNmXY2tDeRDGeQDQLocr3D6Vycvw+2siz6SnjzDXDX1Fjh1hYoSQ59FNB8"
    "pre6oZbV9bv6XJsMAkxdPXxUCwvm9J4K2xBpySAfbIut5TyYg2SC+TK4V28yBlKlcfhTjY/DkTgCBXOPs0H+FaI+eEJAm5tIXv5d"
    "/KJT4cDSQRUSBrNzF2x9Dz1tJhLYwiHqRUnFEMaZY4/9FBFf4VJnyEmw8ENRDozFifQsVw8mqRRSV0ewY2fvllPQkgRUjqdrRzPN"
    "v6qh7KLeymFFrKX93R2kN9YhFSnY176/ICucwwHySf8AEAsNDWAFP38hwYan0XYTN0T681vGoIng4K7iPLS1Ih4aV/2VpjDRi/8r"
    "iOCzOcRajI37grpwIbSkobVtUN3qoD/hRcvLsJv+hby2g647boVMGrPlLbDBkLfExAiur5aYNaiPXTxavgJ36Vkkfn4fZu+nR6gl"
    "phoj29lJ8kc/JHv//XQ9eBd0DVMOrQXyjNfZh58isfoXaHn5oO4I+tkS81BaimzdSvLipbjq89CZs2NWPtptcc3/ps9h3nsXs+m1"
    "mPgGeaHbfxLMg0BXluCJJ0GHsy+exyJIQHl5j07Vka0FvAdr0coJsRWG9SJZh+FqrIC0G37rD5V8cT3+BQD7j5T2yKjGqkjPEqr4"
    "FZm9Om58XFA4N/aAcB6SSaioBEdDMQD5mw62aUWIn32MIdc1tgAwBqIcOn2G+CnjIcs2ADbEAMRxZOubNSRo8uecaySb0R63LKPe"
    "7QXJpNWdebYlSSc76l4HoBpvEFEeV8v5VXsRno9WXKGaCN2YelEyBsG7K36gGDbmBygMIj4282X5RfWZNb7qRHFLvyXS3BT31Ue7"
    "BAHS0kJ03gW4CxYLjdnfFNNhz3kBEU+zPiGN+76TOuP0iEw6oCQ5ehMfYyAXAeoyr26yfu4xL1Ah30BVer4uvx8EYdeHq3T2xE+y"
    "Dz0U0JVzZLOj0xOCIG6WdLS7rjX3WT/vmFY+arjmwJrBFJ8R1mNYPOdjdrctd8vOy2Qff8wShpHs2wfGxvW/MSMzQhTuF60Fa5Hm"
    "ZlCNuv7wiI2+d4mjrmMFC6ZuZz37p+Hoc2iq7QJOKF9ndn0yPbzuemee+zvinNFkqmhoagSJ9/HQVDqtiPiouprcvfdaP39OEx91"
    "fJ9jy5859NDUgSC8tuc4Fk+/B+HbduM72HWPYF/b6OTjPUq6c2QoXugep1Lo9OnizzjLRpevxF1YBZ5/sLP1Ok6p+G//x+YKUjxd"
    "9WluGZOCq4moppPxsrcVaWpmRM0NTqjAT66AFB2EvMy+6HdMSTzVw6ADbD7Bz/KTZLflz8yWj45h7qyvEvAlEkzFj5hiSnH50dn6"
    "+jc4ZcbublIvmhA7nDaU7R6rGw2iavo7PC0DfnD8nZFZKGyI09uBWPz/JM6sRfn9vxMAAAAASUVORK5CYII="
)


# =====================================================================
#  CORE (tanpa GUI) - parsing file dan filter UVP/OVP
# =====================================================================
def base_dir():
    if getattr(sys, "frozen", False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


def resource_path(name):
    """Lokasi file bawaan, baik saat dijalankan sebagai .py maupun sebagai .exe (PyInstaller)."""
    base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    return os.path.join(base, name)


def split_line(line, d):
    if d == " ":
        return line.split()
    return [f.strip().strip('"') for f in line.split(d)]


def num(s, dec_comma=False):
    s = s.strip()
    if dec_comma:
        s = s.replace(",", ".")
    try:
        return float(s)
    except ValueError:
        return float("nan")


def numfrac(fields, dc):
    if not fields:
        return 0.0
    return sum(1 for f in fields if not math.isnan(num(f, dc))) / len(fields)


def valid_v(x):
    """Tegangan pack yang masuk akal: angka hingga dan > 0."""
    return x is not None and not math.isnan(x) and not math.isinf(x) and x > 0


def detect_delim(sample):
    best, best_score = None, 0.0
    for d in [",", ";", "\t", "|", " "]:
        counts = [len(split_line(l, d)) for l in sample]
        mode, freq = Counter(counts).most_common(1)[0]
        score = (mode - 1) * freq / len(counts)
        if mode >= 3 and score > best_score:
            best, best_score = d, score
    if best is None:
        raise ValueError("Pemisah kolom (delimiter) tidak dikenali. "
                         "Pastikan file .CDS berbentuk teks/tabel.")
    return best


def find_full_header(sp, dc):
    """Indeks baris header pertama yang memuat Cell 1..N_CELLS lengkap, atau None."""
    for j, row in enumerate(sp):
        if len(row) < N_CELLS or numfrac(row, dc) >= 0.5:
            continue                      # bukan header (terlalu pendek / berisi angka)
        if auto_detect(row)[1]:           # [1] = complete
            return j
    return None


def parse_cds(path):
    """Baca file .CDS berbasis teks (CSV/TSV/semicolon/spasi) -> dict."""
    raw = open(path, "rb").read()
    has_bom16 = raw.startswith((b"\xff\xfe", b"\xfe\xff"))
    if not has_bom16 and raw[:4096].count(b"\x00") > 50:
        raise ValueError("File tampak berformat biner (bukan teks), "
                         "sehingga belum bisa dibaca oleh aplikasi ini.")
    if has_bom16:
        text = raw.decode("utf-16")
    else:
        try:
            text = raw.decode("utf-8-sig")
        except UnicodeDecodeError:
            text = raw.decode("cp1252", errors="replace")

    lines = [(n + 1, l) for n, l in enumerate(text.splitlines()) if l.strip()]
    if len(lines) < 3:
        raise ValueError("File kosong atau terlalu pendek.")

    delim = detect_delim([l for _, l in lines[:200]])
    dc = delim != ","
    sp = [split_line(l, delim) for _, l in lines]

    # --- cari header lengkap (Cell 1..23); coba pemisah lain bila perlu ---
    hdr_row = find_full_header(sp, dc)
    if hdr_row is None:
        for d in [",", ";", "\t", "|", " "]:
            if d == delim:
                continue
            sp_try = [split_line(l, d) for _, l in lines]
            h = find_full_header(sp_try, d != ",")
            if h is not None:
                delim, dc, sp, hdr_row = d, d != ",", sp_try, h
                break

    skipped, header_line = 0, None
    if hdr_row is not None:
        headers = sp[hdr_row]
        ncols = len(headers)
        start = next((i for i in range(hdr_row + 1, len(sp))
                      if len(sp[i]) == ncols and numfrac(sp[i], dc) >= 0.6), None)
        if start is None:
            raise ValueError("Header lengkap ditemukan di baris %d, tetapi tidak ada "
                             "baris data numerik setelahnya." % lines[hdr_row][0])
        skipped = sum(1 for i in range(hdr_row) if numfrac(sp[i], dc) >= 0.6)
        header_line = lines[hdr_row][0]
    else:
        start = None
        for i in range(len(sp) - 1):
            a, b = sp[i], sp[i + 1]
            if len(a) >= 3 and len(a) == len(b) and numfrac(a, dc) >= 0.6 and numfrac(b, dc) >= 0.6:
                start = i
                break
        if start is None:
            raise ValueError("Baris data numerik tidak ditemukan di dalam file.")
        ncols = len(sp[start])
        headers = None
        for j in range(start - 1, -1, -1):
            if len(sp[j]) == ncols and numfrac(sp[j], dc) < 0.5:
                headers = sp[j]
                break
        if headers is None:
            headers = ["Kolom %d" % (i + 1) for i in range(ncols)]

    rows, linenos = [], []
    for i in range(start, len(sp)):
        if len(sp[i]) == ncols:
            rows.append(sp[i])
            linenos.append(lines[i][0])
    return {"headers": headers, "rows": rows, "linenos": linenos,
            "delim": delim, "dc": dc,
            "skipped_rows": skipped, "header_line": header_line}


CELL_PATTERNS = [
    re.compile(r"(?:cell|cel|sel)\D{0,16}?0*(\d{1,2})(?!\d)", re.I),
    re.compile(r"^(?:c|v|cv|u|vc)[\s_\-]?0*(\d{1,2})(?:\s*[\(\[].*[\)\]])?$", re.I),
]
EXCLUDE = ("temp", "ntc", "bal", "soc", "soh", "res", "imp")


def auto_detect(headers):
    found = {}
    for i, h in enumerate(headers):
        hl = h.lower()
        if any(x in hl for x in EXCLUDE):
            continue
        for p in CELL_PATTERNS:
            m = p.search(h.strip())
            if m:
                n = int(m.group(1))
                if 1 <= n <= N_CELLS and n not in found:
                    found[n] = i
                break
    soc_idx = next((i for i, h in enumerate(headers)
                    if "soc" in h.lower() and "soh" not in h.lower()), None)
    time_idx = next((i for i, h in enumerate(headers)
                     if any(k in h.lower() for k in ("time", "date", "waktu"))), None)
    cell_idx = [found[n] for n in sorted(found)]
    complete = len(found) == N_CELLS
    return cell_idx, complete, soc_idx, time_idx


def build_dataset(parsed, cell_idx, soc_idx, time_idx):
    dc = parsed["dc"]
    raw = [[num(r[c], dc) for c in cell_idx] for r in parsed["rows"]]
    allv = [v for row in raw for v in row if not math.isnan(v)]
    if not allv:
        raise ValueError("Kolom cell yang dipilih tidak berisi angka.")
    scale = 0.001 if median(allv) > 100 else 1.0   # mV -> V
    cells = []
    for row in raw:
        cells.append(None if any(math.isnan(v) for v in row) else [v * scale for v in row])

    soc = None
    if soc_idx is not None:
        soc = [num(r[soc_idx], dc) for r in parsed["rows"]]
        valid = [s for s in soc if not math.isnan(s)]
        if valid and max(valid) <= 1.5:
            soc = [s * 100 for s in soc]
    times = [r[time_idx] for r in parsed["rows"]] if time_idx is not None else None
    cyc_idx = next((i for i, h in enumerate(parsed["headers"])
                    if any(k in h.lower() for k in ("cycle", "siklus"))), None)
    cycle = None
    if cyc_idx is not None:
        cycle = [int(c) if not math.isnan(c) else 0
                 for c in (num(r[cyc_idx], dc) for r in parsed["rows"])]
    return {"cells": cells, "soc": soc, "times": times, "cycle": cycle,
            "linenos": parsed["linenos"], "unit_mv": scale != 1.0,
            "skipped_records": parsed.get("skipped_rows", 0),
            "header_line": parsed.get("header_line"), "header_level": "cells"}


SQLITE_MAGIC = b"SQLite format 3\x00"


def is_sqlite(path):
    with open(path, "rb") as f:
        return f.read(16) == SQLITE_MAGIC


def _filetime_str(ft):
    try:
        return (datetime(1601, 1, 1) + timedelta(microseconds=ft // 10)).strftime("%Y-%m-%d %H:%M:%S")
    except Exception:
        return "-"


def sqlite_layout(fields, block):
    """Offset siap pakai dari satu header RecordSampDec_*.
    None bila VCELL_1..VCELL_23 tidak lengkap. 'full' = juga memuat STRING_VOLT,
    kapasitas charge, kapasitas discharge, dan minimal satu CTemp."""
    vc = [fields.get("VCELL_%d" % i) for i in range(1, N_CELLS + 1)]
    if any(v is None for v in vc):
        return None
    offs = [v[0] for v in vc]
    g = lambda n: fields[n][0] if n in fields else None
    tmp = [fields["CTemp_%d" % i][0] for i in (1, 2, 3) if "CTemp_%d" % i in fields]
    lay = {"offs": offs, "prec": vc[0][3], "block": block,
           "soc": g("SOC"), "cur": g("STRING_CURRENT"), "vol": g("STRING_VOLT"),
           "time": g("STRING_SYSTEM_TIME"), "cyc": g("CYCLE"),
           "chg": g("STRING_CHARGE_CAPCITY"), "dch": g("STRING_DISCHARGE_CAPCITY"),
           "tmp": tmp}
    lay["full"] = (lay["vol"] is not None and lay["chg"] is not None
                   and lay["dch"] is not None and bool(tmp))
    return lay


def read_cds_sqlite(path):
    """Baca .CDS native (database SQLite dari tester baterai).
    Tata letak kolom dibaca per step dari RecordSampDec_<hash>; data dari RecordData_<n>.
    Pemetaan step -> header: RecordStep.RecordSamp (angka 32-bit, hex = nama tabel).
    Setiap record = blockSize byte, nilai float32 little-endian
    (kapasitas charge/discharge = double 8 byte); dibaca vektor dengan NumPy.
    Filter header: step yang header-nya tidak lengkap dilewati, dan rekaman awal
    yang tegangan 23 cell-nya belum valid dibuang."""
    tmp = None
    try:
        uri = __import__("pathlib").Path(path).resolve().as_uri() + "?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        con.execute("select count(*) from sqlite_master").fetchone()
    except sqlite3.Error:
        tmp = os.path.join(tempfile.gettempdir(), "cds_copy_%d.db" % os.getpid())
        shutil.copyfile(path, tmp)
        con = sqlite3.connect(tmp)
    try:
        tables = [r[0] for r in con.execute("select name from sqlite_master where type='table'")]
        dec = [t for t in tables if t.startswith("RecordSampDec_")]
        if not dec:
            raise ValueError("Struktur kolom data (RecordSampDec_*) tidak ditemukan di file .CDS ini.")

        # --- 1) baca SEMUA header, simpan yang memuat 23 cell lengkap ---
        layouts, n_found = {}, {}
        for t in sorted(dec):
            fields, block = {}, None
            for off, bsz, name, lang, dt, dl, prec in con.execute(
                    'select offAddrInBlockData,blockSize,showName,languageResoureStr,'
                    'dataType,dataLen,decimalPrecision from "%s"' % t):
                block = bsz
                fields[name] = (off, dt, dl, prec or 0)
                if lang:
                    fields[lang] = (off, dt, dl, prec or 0)
            key = t[len("RecordSampDec_"):]
            n_found[key] = sum(("VCELL_%d" % i) in fields for i in range(1, N_CELLS + 1))
            lay = sqlite_layout(fields, block)
            if lay:
                layouts[key] = lay
        if not layouts:
            raise ValueError("Tidak ada header lengkap VCELL_1..VCELL_%d di semua RecordSampDec_* "
                             "(paling banyak ditemukan: %d kolom)." % (N_CELLS, max(n_found.values())))
        full = {k: l for k, l in layouts.items() if l["full"]}
        if full and REQUIRE_FULL_HEADER:
            usable, level = full, "full"
        else:
            usable, level = layouts, "cells"
        default = sorted(usable, key=lambda k: (len(k), k))[0]

        # --- pemetaan step -> header lewat RecordStep.RecordSamp ---
        step_key = {}
        try:
            for sid, rs in con.execute("select StepID, RecordSamp from RecordStep"):
                step_key[int(sid)] = "%08X" % (int(rs) & 0xFFFFFFFF)
        except (sqlite3.Error, TypeError, ValueError):
            pass

        def key_of(step):
            k = step_key.get(step)
            if k in n_found:
                return k
            if str(step) in n_found:          # penamaan per nomor step (cadangan)
                return str(step)
            return None

        recs = sorted((int(m.group(1)), t) for t in tables
                      for m in [re.fullmatch(r"RecordData_(\d+)", t)] if m)
        if not recs:
            raise ValueError("Tabel RecordData_* tidak ditemukan.")

        # --- 2) baca data (vektor); step dengan header tidak lengkap dilewati ---
        cells, soc, times, steps, cur, vol, cyc_raw = [], [], [], [], [], [], []
        chg_cap, dch_cap, ctemp, linenos = [], [], [], []
        skipped_steps, guessed, nrec = [], [], 0
        for step, t in recs:
            key = key_of(step)
            if key is None:
                lay = usable[default]
                if len(n_found) > 1:
                    guessed.append(step)      # beberapa header tapi pemetaan tidak ketemu
            elif key not in usable:
                skipped_steps.append(step)
                continue
            else:
                lay = usable[key]
            block, offs, prec = lay["block"], lay["offs"], lay["prec"]
            cidx = np.array([o + j for o in offs for j in range(4)])
            for blob, cnt in con.execute('select RecordDataBlock,Count from "%s" order by DataID' % t):
                n = len(blob) // block
                if n == 0:
                    continue
                a = np.frombuffer(blob, dtype=np.uint8, count=n * block).reshape(n, block)

                def col(o, dt, size):
                    return np.ascontiguousarray(a[:, o:o + size]).view(dt).reshape(n)
                nanv = np.full(n, np.nan)
                cv = np.ascontiguousarray(a[:, cidx]).view("<f4").reshape(n, N_CELLS).astype(np.float64)
                good = np.isfinite(cv).all(axis=1).tolist()
                rounded = np.round(cv, prec).tolist()
                cells.extend(rounded[i] if good[i] else None for i in range(n))
                soc.extend((col(lay["soc"], "<f4", 4) if lay["soc"] is not None else nanv).tolist())
                cur.extend((col(lay["cur"], "<f4", 4) if lay["cur"] is not None else nanv).tolist())
                vol.extend((col(lay["vol"], "<f4", 4) if lay["vol"] is not None else nanv).tolist())
                cyc_raw.extend((col(lay["cyc"], "<f4", 4) if lay["cyc"] is not None else np.zeros(n)).tolist())
                if lay["time"] is not None:
                    times.extend(_filetime_str(int(v)) for v in col(lay["time"], "<u8", 8))
                else:
                    times.extend(["-"] * n)
                chg_cap.extend((col(lay["chg"], "<f8", 8) if lay["chg"] is not None else nanv).tolist())
                dch_cap.extend((col(lay["dch"], "<f8", 8) if lay["dch"] is not None else nanv).tolist())
                if lay["tmp"]:
                    tm = np.stack([col(o, "<f4", 4) for o in lay["tmp"]], axis=1)
                    ctemp.extend(map(tuple, tm.tolist()))
                else:
                    ctemp.extend([()] * n)
                steps.extend([step] * n)
                linenos.extend(range(nrec + 1, nrec + n + 1))
                nrec += n
        if not cells:
            raise ValueError("Tidak ada record data di dalam file.")

        # --- 3) buang rekaman awal sampai tegangan 23 cell valid ---
        first = next((i for i, c in enumerate(cells) if c is not None), None)
        if first is None:
            raise ValueError("Tidak ada rekaman dengan tegangan %d cell yang valid." % N_CELLS)
        if first:
            for lst in (cells, soc, times, steps, cur, vol, cyc_raw, chg_cap, dch_cap, ctemp, linenos):
                del lst[:first]

        has = lambda k: any(l[k] is not None for l in usable.values())
        cycle = None
        if has("cyc"):
            vals = [0.0 if (math.isnan(v) or math.isinf(v)) else v for v in cyc_raw]
            if any(abs(v - round(v)) > 1e-3 for v in vals):   # tersimpan skala 0.001 (0.019 = cycle 19)
                vals = [v * 1000.0 for v in vals]
            cycle = [int(round(v)) for v in vals]
        info = {}
        try:
            r = con.execute("select ComputerName,TemplateName from ChannelStartInfo").fetchone()
            info = {"pc": r[0], "template": r[1]}
        except Exception:
            pass
        return {"cells": cells,
                "soc": soc if has("soc") else None,
                "times": times, "linenos": linenos,
                "steps": steps, "current": cur, "vpack": vol if has("vol") else None, "cycle": cycle,
                "chg_cap": chg_cap if has("chg") else None,
                "dchg_cap": dch_cap if has("dch") else None,
                "ctemp": ctemp if any(l["tmp"] for l in usable.values()) else None,
                "unit_mv": False, "source": "sqlite", "info": info,
                "header_level": level, "skipped_steps": skipped_steps,
                "guessed_steps": guessed,
                "skipped_records": first, "header_line": None}
    finally:
        con.close()
        if tmp:
            try:
                os.remove(tmp)
            except OSError:
                pass


def _events(mask, keyf, pick_min, gap, pick, cyc):
    """Kembalikan dict {nomor_cycle: indeks_baris}. Run dipecah di pergantian cycle."""
    runs, cur, last = [], [], None
    for i, m in enumerate(mask):
        if not m:
            continue
        if cur and (i - last > gap + 1 or (cyc is not None and cyc[i] != cyc[cur[-1]])):
            runs.append(cur)
            cur = []
        cur.append(i)
        last = i
    if cur:
        runs.append(cur)

    def choose(rows):
        if pick == "first":
            return min(rows)
        if pick == "last":
            return max(rows)
        return (min if pick_min else max)(rows, key=keyf)

    picked = [choose(r) for r in runs]
    out = {}
    if cyc is None:
        for n, r in enumerate(picked):
            out[n + 1] = r
    else:
        groups = {}
        for r in picked:
            groups.setdefault(cyc[r], []).append(r)
        for k in sorted(groups):
            out[k] = choose(groups[k])
    return out


def analyze_core(ds, mode, tol, uvp_v, ovp_v, gap, pick="extreme"):
    """Return (uvp, ovp, mode_dipakai); uvp/ovp = {cycle: indeks baris}."""
    cells = ds["cells"]
    if mode == "soc" and ds["soc"] is not None:
        soc = ds["soc"]
        um = [c is not None and not math.isnan(s) and s <= tol for c, s in zip(cells, soc)]
        om = [c is not None and not math.isnan(s) and s >= 100 - tol for c, s in zip(cells, soc)]
        used = "soc"
    else:
        um = [c is not None and min(c) <= uvp_v for c in cells]
        om = [c is not None and max(c) >= ovp_v for c in cells]
        used = "volt"
    cyc = ds.get("cycle")
    uvp = _events(um, lambda i: min(cells[i]), True, gap, pick, cyc)
    ovp = _events(om, lambda i: max(cells[i]), False, gap, pick, cyc)
    return uvp, ovp, used


def summarize(v):
    lo, hi = min(v), max(v)
    return {"min_cell": v.index(lo) + 1, "min_v": lo,
            "max_cell": v.index(hi) + 1, "max_v": hi,
            "spread_mv": (hi - lo) * 1000.0, "mean_v": mean(v)}


# =====================================================================
#  CAPACITY & TEMPERATURE (charge / discharge)
# =====================================================================
def _fin(x):
    """Nilai float yang valid, selain itu 0.0."""
    return x if (x is not None and not math.isnan(x) and not math.isinf(x)) else 0.0


def build_segments(ds):
    """Pecah rekaman menjadi segmen = deretan baris berurutan dengan nomor step sama.
    Tiap segmen diberi jenis CHG / DCHG / REST dan kapasitasnya (kapasitas
    di-reset oleh tester pada setiap step)."""
    steps, chg, dch = ds.get("steps"), ds.get("chg_cap"), ds.get("dchg_cap")
    if not steps or chg is None or dch is None:
        return []
    raw, s, n = [], 0, len(steps)
    for i in range(1, n + 1):
        if i == n or steps[i] != steps[s]:
            c = max(_fin(chg[j]) for j in range(s, i))
            d = max(_fin(dch[j]) for j in range(s, i))
            raw.append((steps[s], s, i - 1, c, d))
            s = i
    # ambang adaptif: step istirahat dengan kapasitas sangat kecil tidak dihitung charge/discharge
    peak = max((max(c, d) for _, _, _, c, d in raw), default=0.0)
    thr = max(CAP_MIN_AH, CAP_REL_MIN * peak)
    segs = []
    for step, first, last, c, d in raw:
        if c >= thr and c >= d:
            kind, cap = "CHG", c
        elif d >= thr:
            kind, cap = "DCHG", d
        else:
            kind, cap = "REST", 0.0
        segs.append({"step": step, "first": first, "last": last, "kind": kind, "cap": cap})
    return segs


def _blocks(segs, kind):
    """Kelompokkan segmen bertipe `kind` yang berurutan (tanpa disela jenis lain)."""
    out, cur = [], []
    for sg in segs:
        if sg["kind"] == kind:
            cur.append(sg)
        elif cur:
            out.append(cur)
            cur = []
    if cur:
        out.append(cur)
    return out


def _temp_range(ds, block):
    tmp = ds.get("ctemp")
    if not tmp or not block:
        return None
    vals = []
    for sg in block:
        for row in tmp[sg["first"]:sg["last"] + 1]:
            vals.extend(v for v in row if not (math.isnan(v) or math.isinf(v)))
    return (min(vals), max(vals)) if vals else None


def capacity_temperature(ds, segs, idx_uvp, idx_ovp):
    """Hitung kapasitas dan rentang suhu untuk satu cycle.
    Charge    : blok step charge terakhir yang dimulai sebelum/pada titik OVP.
    Discharge : blok step discharge penuh yang mengikuti blok charge tsb;
                jika tidak ada, blok discharge sebelum titik UVP (parsial)."""
    chg_blocks, dch_blocks = _blocks(segs, "CHG"), _blocks(segs, "DCHG")
    cb = None
    if idx_ovp is not None:
        c = [b for b in chg_blocks if b[0]["first"] <= idx_ovp]
        cb = c[-1] if c else None
    db, partial = None, False
    if cb is not None:
        after = [b for b in dch_blocks if b[0]["first"] > cb[-1]["last"]]
        if after:
            db = after[0]
    if db is None and idx_uvp is not None:
        before = [b for b in dch_blocks if b[0]["first"] <= idx_uvp]
        if before:
            db, partial = before[-1], True
    return {
        "cap_chg": sum(s["cap"] for s in cb) if cb else None,
        "cap_dchg": sum(s["cap"] for s in db) if db else None,
        "steps_chg": [s["step"] for s in cb] if cb else None,
        "steps_dchg": [s["step"] for s in db] if db else None,
        "dchg_partial": partial,
        "t_chg": _temp_range(ds, cb),
        "t_dchg": _temp_range(ds, db),
        "ovp_row": idx_ovp, "uvp_row": idx_uvp, "n": 1,
    }


def aggregate_captemp(results):
    """Rata-rata kapasitas dan rentang suhu gabungan dari beberapa cycle."""
    rs = [r for r in results if r]

    def avg(k):
        v = [r[k] for r in rs if r[k] is not None]
        return mean(v) if v else None

    def rng(k):
        v = [r[k] for r in rs if r[k] is not None]
        return (min(a for a, _ in v), max(b for _, b in v)) if v else None
    return {"cap_chg": avg("cap_chg"), "cap_dchg": avg("cap_dchg"),
            "steps_chg": None, "steps_dchg": None, "dchg_partial": False,
            "t_chg": rng("t_chg"), "t_dchg": rng("t_dchg"),
            "ovp_row": None, "uvp_row": None, "n": len(rs)}


def fmt_ah(v):
    return "-" if v is None else "%.3f Ah" % v


def fmt_rng(r):
    return "-" if not r else "%g \u2013 %g \u00B0C" % (round(r[0], 1), round(r[1], 1))


def fmt_steps(ids):
    """[9, 10] -> '9\u201310'; [12, 14] -> '12, 14'."""
    if not ids:
        return "-"
    if len(ids) > 1 and all(b - a == 1 for a, b in zip(ids, ids[1:])):
        return "%d\u2013%d" % (ids[0], ids[-1])
    return ", ".join(str(i) for i in ids)


# =====================================================================
#  GUI  (tema futuristik)
# =====================================================================
PICKS = {"Ekstrem (cell terendah/tertinggi)": "extreme",
         "Rekaman pertama saat kondisi tercapai": "first",
         "Rekaman terakhir saat kondisi tercapai": "last"}
ALL_LABEL = "Semua cycle (rata-rata)"


def run_gui():
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox
    import matplotlib
    matplotlib.use("TkAgg")
    from matplotlib.figure import Figure
    from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg, NavigationToolbar2Tk

    CFG = os.path.join(base_dir(), "cds_viewer_config.json")
    FONT = "Segoe UI"

    def load_cfg():
        try:
            return json.load(open(CFG, encoding="utf-8"))
        except Exception:
            return {}

    def save_cfg(c):
        try:
            json.dump(c, open(CFG, "w", encoding="utf-8"), indent=2)
        except Exception:
            pass

    def setup_style(root):
        root.configure(bg=BG)
        st = ttk.Style()
        try:
            st.theme_use("clam")
        except tk.TclError:
            pass
        st.configure(".", background=BG, foreground=FG, fieldbackground=PANEL2,
                     bordercolor=BORDER, lightcolor=PANEL, darkcolor=PANEL,
                     troughcolor=PANEL, font=(FONT, 10))
        st.configure("TFrame", background=BG)
        st.configure("TLabel", background=BG, foreground=FG)
        st.configure("Muted.TLabel", foreground=MUTED)
        st.configure("TLabelframe", background=BG, bordercolor=BORDER)
        st.configure("TLabelframe.Label", background=BG, foreground=ACC,
                     font=(FONT, 10, "bold"))
        st.configure("TButton", background=PANEL2, foreground=ACC, bordercolor=ACC,
                     focusthickness=0, padding=(12, 5), font=(FONT, 10, "bold"))
        st.map("TButton", background=[("active", ACC), ("pressed", "#00b8cc")],
               foreground=[("active", BG)])
        for w in ("TRadiobutton", "TCheckbutton"):
            st.configure(w, background=BG, foreground=FG, indicatorcolor=PANEL2)
            st.map(w, background=[("active", BG)], foreground=[("active", ACC)],
                   indicatorcolor=[("selected", ACC), ("active", PANEL2)])
        for w in ("TCombobox", "TSpinbox"):
            st.configure(w, fieldbackground=PANEL2, background=PANEL2, foreground=FG,
                         arrowcolor=ACC, bordercolor=BORDER, insertcolor=FG)
        st.map("TCombobox", fieldbackground=[("readonly", PANEL2)],
               foreground=[("readonly", FG)], selectbackground=[("readonly", PANEL2)],
               selectforeground=[("readonly", FG)])
        st.configure("Treeview", background=PANEL, fieldbackground=PANEL, foreground=FG,
                     rowheight=18, bordercolor=BORDER)
        st.configure("Treeview.Heading", background=PANEL2, foreground=ACC,
                     font=(FONT, 9, "bold"), relief="flat")
        st.map("Treeview", background=[("selected", BORDER)])
        root.option_add("*TCombobox*Listbox.background", PANEL2)
        root.option_add("*TCombobox*Listbox.foreground", FG)
        root.option_add("*TCombobox*Listbox.selectBackground", ACC)
        root.option_add("*TCombobox*Listbox.selectForeground", BG)

    class MapDialog:
        """Dialog pemetaan kolom bila deteksi otomatis tidak lengkap (file teks)."""
        def __init__(self, parent, headers, pre_cells, pre_soc):
            self.result = None
            self.top = tk.Toplevel(parent)
            self.top.title("Pemetaan Kolom")
            self.top.configure(bg=BG)
            self.top.transient(parent)
            self.top.grab_set()
            ttk.Label(self.top, wraplength=460, justify="left", text=(
                "Kolom cell tidak terdeteksi lengkap. Pilih tepat %d kolom "
                "tegangan cell (urutan mengikuti urutan kolom di file) dan "
                "kolom SOC." % N_CELLS)).pack(padx=10, pady=8, anchor="w")
            f = ttk.Frame(self.top)
            f.pack(fill="x", padx=10)
            ttk.Label(f, text="Kolom SOC:").pack(side="left")
            self.soc_var = tk.StringVar()
            opts = ["(tidak ada)"] + ["%d: %s" % (i, h) for i, h in enumerate(headers)]
            self.cb = ttk.Combobox(f, textvariable=self.soc_var, values=opts,
                                   state="readonly", width=40)
            self.cb.current(0 if pre_soc is None else pre_soc + 1)
            self.cb.pack(side="left", padx=6)
            lf = ttk.Frame(self.top)
            lf.pack(fill="both", expand=True, padx=10, pady=8)
            self.lb = tk.Listbox(lf, selectmode="multiple", exportselection=False,
                                 height=18, width=60, bg=PANEL2, fg=FG,
                                 selectbackground=ACC, selectforeground=BG,
                                 highlightthickness=0, relief="flat")
            sb = ttk.Scrollbar(lf, command=self.lb.yview)
            self.lb.config(yscrollcommand=sb.set)
            for i, h in enumerate(headers):
                self.lb.insert("end", "%d: %s" % (i, h))
            for i in pre_cells:
                self.lb.selection_set(i)
            self.lb.pack(side="left", fill="both", expand=True)
            sb.pack(side="left", fill="y")
            ttk.Button(self.top, text="OK", command=self.ok).pack(pady=8)

        def ok(self):
            sel = list(self.lb.curselection())
            if len(sel) != N_CELLS:
                messagebox.showerror("Pemetaan", "Anda memilih %d kolom. Harus tepat %d."
                                     % (len(sel), N_CELLS), parent=self.top)
                return
            s = self.cb.current()
            self.result = (sel, None if s <= 0 else s - 1)
            self.top.destroy()

        def show(self):
            self.top.wait_window()
            return self.result

    class App:
        def __init__(self, root):
            self.root = root
            root.title(APP_TITLE)
            # ukuran jendela menyesuaikan layar
            sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
            w, h = min(1420, sw - 40), min(1020, sh - 90)
            root.geometry("%dx%d+%d+%d" % (w, h, max(0, (sw - w) // 2), max(0, (sh - h) // 2 - 20)))
            root.minsize(min(1180, w), min(800, h))
            setup_style(root)
            self.cfg = load_cfg()
            self.ds = None
            self.segs = []                         # segmen step (charge/discharge/rest)
            self.file_name = ""
            self.delim = ""
            self.uvp_ev, self.ovp_ev = {}, {}      # {cycle: indeks baris}
            self.cycles = []
            self.ev_values = [ALL_LABEL]
            self.sel_cycle = None
            self.tot_u, self.tot_o = None, None    # TOTAL = jumlah 23 cell saat UVP / OVP
            self.vp_u, self.vp_o = None, None      # VPACK = STRING_VOLT dari tester
            self.used_mode = "soc"
            self.lab_u, self.lab_o = "UVP", "OVP"
            self.mode_var = tk.StringVar(value="soc")
            self.tol_var = tk.DoubleVar(value=0.5)
            self.uvp_v = tk.DoubleVar(value=2.80)
            self.ovp_v = tk.DoubleVar(value=4.20)
            self.gap_var = tk.IntVar(value=5)
            self.vtol_var = tk.DoubleVar(value=1.0)    # toleransi verifikasi Vpack (V)
            self.pick_var = tk.StringVar(value="Ekstrem (cell terendah/tertinggi)")
            self.event_var = tk.StringVar()
            self.split_var = tk.BooleanVar(value=False)
            self.build_ui()

        # ---------------- UI ----------------
        def card(self, parent, title, color):
            f = tk.Frame(parent, bg=PANEL, highlightbackground=color, highlightthickness=1)
            tk.Label(f, text=title, bg=PANEL, fg=MUTED,
                     font=(FONT, 8, "bold")).pack(anchor="w", padx=10, pady=(6, 0))
            v = tk.Label(f, text="-", bg=PANEL, fg=color, font=(FONT, 15, "bold"))
            v.pack(anchor="w", padx=10, pady=(0, 6))
            return f, v

        def card_sub(self, parent, title, color):
            """Kartu dengan baris keterangan kecil di bawah nilai."""
            f = tk.Frame(parent, bg=PANEL, highlightbackground=color, highlightthickness=1)
            tk.Label(f, text=title, bg=PANEL, fg=MUTED,
                     font=(FONT, 8, "bold")).pack(anchor="w", padx=10, pady=(5, 0))
            v = tk.Label(f, text="-", bg=PANEL, fg=color, font=(FONT, 15, "bold"))
            v.pack(anchor="w", padx=10)
            s = tk.Label(f, text=" ", bg=PANEL, fg=MUTED, font=(FONT, 8))
            s.pack(anchor="w", padx=10, pady=(0, 5))
            return f, v, s

        def build_captemp_panel(self):
            pn = tk.Frame(self.root, bg=BG)
            pn.pack(fill="x", side="bottom", padx=12, pady=(0, 6))
            self.ct_title = tk.Label(pn, text="KAPASITAS & SUHU", bg=BG, fg=ACC,
                                     font=(FONT, 9, "bold"))
            self.ct_title.grid(row=0, column=0, columnspan=4, sticky="w", pady=(0, 3))
            specs = (("CAPACITY CHARGE", COL_OVP),
                     ("CAPACITY DISCHARGE", COL_UVP),
                     ("TEMP CHARGE (MIN\u2013MAX)", COL_TMP),
                     ("TEMP DISCHARGE (MIN\u2013MAX)", COL_TMP))
            self.ct_val, self.ct_sub = [], []
            for i, (t, c) in enumerate(specs):
                f, v, s = self.card_sub(pn, t, c)
                pn.columnconfigure(i, weight=1, uniform="ct")
                f.grid(row=1, column=i, sticky="ew", padx=(0 if i == 0 else 6, 0))
                self.ct_val.append(v)
                self.ct_sub.append(s)

        def build_ui(self):
            # --- header ---
            hd = tk.Frame(self.root, bg=BG)
            hd.pack(fill="x", padx=12, pady=(10, 0))
            tk.Label(hd, text="\u25C6 BATTERY CELL ANALYZER", bg=BG, fg=ACC,
                     font=(FONT, 17, "bold")).pack(side="left")
            tk.Label(hd, text="   UVP  \u00B7  OVP  \u00B7  23 CELLS", bg=BG, fg=MUTED,
                     font=(FONT, 10)).pack(side="left", pady=(7, 0))
            tk.Frame(self.root, bg=ACC, height=2).pack(fill="x", padx=12, pady=(6, 6))

            bar = ttk.Frame(self.root)
            bar.pack(fill="x", padx=12)
            self.btn_open = ttk.Button(bar, text="BUKA FILE .CDS", command=self.open_file)
            self.btn_open.pack(side="left")
            ttk.Button(bar, text="EKSPOR CSV", command=self.export_csv).pack(side="left", padx=6)
            ttk.Button(bar, text="KIRIM KE API", command=self.api_dialog).pack(side="left")
            self.file_lbl = ttk.Label(bar, text="Belum ada file dimuat.", style="Muted.TLabel")
            self.file_lbl.pack(side="left", padx=14)

            # --- filter ---
            st = ttk.LabelFrame(self.root, text=" FILTER ", padding=8)
            st.pack(fill="x", padx=12, pady=(8, 0))
            ttk.Radiobutton(st, text="Berdasarkan SOC", variable=self.mode_var,
                            value="soc").grid(row=0, column=0, sticky="w")
            ttk.Label(st, text="Toleransi SOC (%):").grid(row=0, column=1, padx=(12, 2))
            ttk.Spinbox(st, from_=0, to=5, increment=0.1, width=5,
                        textvariable=self.tol_var).grid(row=0, column=2)
            ttk.Radiobutton(st, text="Berdasarkan Tegangan Cell", variable=self.mode_var,
                            value="volt").grid(row=0, column=3, padx=(22, 0))
            ttk.Label(st, text="UVP \u2264 (V):").grid(row=0, column=4, padx=(12, 2))
            ttk.Spinbox(st, from_=0, to=5, increment=0.05, width=6,
                        textvariable=self.uvp_v).grid(row=0, column=5)
            ttk.Label(st, text="OVP \u2265 (V):").grid(row=0, column=6, padx=(12, 2))
            ttk.Spinbox(st, from_=0, to=5, increment=0.05, width=6,
                        textvariable=self.ovp_v).grid(row=0, column=7)
            ttk.Label(st, text="Gabung jeda (baris):").grid(row=0, column=8, padx=(22, 2))
            ttk.Spinbox(st, from_=0, to=1000, width=5,
                        textvariable=self.gap_var).grid(row=0, column=9)
            ttk.Label(st, text="Titik acuan:").grid(row=1, column=0, sticky="w", pady=(8, 0))
            ttk.Combobox(st, textvariable=self.pick_var, state="readonly", width=34,
                         values=list(PICKS)).grid(row=1, column=1, columnspan=4,
                                                  sticky="w", pady=(8, 0))
            ttk.Label(st, text="Toleransi Vpack (V):").grid(row=1, column=5, columnspan=2,
                                                            sticky="e", padx=(12, 2), pady=(8, 0))
            vsp = ttk.Spinbox(st, from_=0, to=20, increment=0.1, width=6,
                              textvariable=self.vtol_var, command=self.refresh)
            vsp.grid(row=1, column=7, pady=(8, 0))
            vsp.bind("<Return>", lambda e: self.refresh())
            ttk.Button(st, text="TERAPKAN", command=self.analyze).grid(
                row=0, column=10, rowspan=2, padx=(18, 0))

            # --- cycle ---
            sel = ttk.Frame(self.root)
            sel.pack(fill="x", padx=12, pady=(8, 0))
            ttk.Label(sel, text="CYCLE:", foreground=ACC,
                      font=(FONT, 10, "bold")).pack(side="left")
            ttk.Button(sel, text="\u25C0", width=3,
                       command=lambda: self.step_cycle(-1)).pack(side="left", padx=(8, 2))
            self.ev_cb = ttk.Combobox(sel, textvariable=self.event_var, state="readonly", width=26)
            self.ev_cb.pack(side="left")
            self.ev_cb.bind("<<ComboboxSelected>>", lambda e: self.refresh())
            ttk.Button(sel, text="\u25B6", width=3,
                       command=lambda: self.step_cycle(1)).pack(side="left", padx=(2, 12))
            ttk.Checkbutton(sel, text="Dua panel (skala Y terpisah / zoom)",
                            variable=self.split_var, command=self.refresh).pack(side="left", padx=10)

            # --- KPI cards ---
            kp = tk.Frame(self.root, bg=BG)
            kp.pack(fill="x", padx=12, pady=(10, 0))
            self.k_cycle, self.v_cycle = self.card(kp, "CYCLE TERPILIH", ACC)
            self.k_umin, self.v_umin = self.card(kp, "UVP \u00B7 CELL TERENDAH", COL_UVP)
            self.k_uspr, self.v_uspr = self.card(kp, "UVP \u00B7 SPREAD", COL_UVP)
            self.k_omax, self.v_omax = self.card(kp, "OVP \u00B7 CELL TERTINGGI", COL_OVP)
            self.k_ospr, self.v_ospr = self.card(kp, "OVP \u00B7 SPREAD", COL_OVP)
            self.k_vp, self.v_vp = self.card(kp, "VERIFIKASI VPACK", ACC)
            for i, c in enumerate((self.k_cycle, self.k_umin, self.k_uspr,
                                   self.k_omax, self.k_ospr, self.k_vp)):
                kp.columnconfigure(i, weight=1, uniform="k")
                c.grid(row=0, column=i, sticky="ew", padx=(0 if i == 0 else 6, 0))

            # --- status bar + panel kapasitas/suhu (dipasang di bawah, sebelum chart) ---
            self.status = tk.Label(self.root, text="Siap.", bg=PANEL, fg=MUTED, anchor="w",
                                   font=(FONT, 9), padx=10, pady=3)
            self.status.pack(fill="x", side="bottom")
            self.build_captemp_panel()

            # --- chart + tabel ---
            main = ttk.Frame(self.root)
            main.pack(fill="both", expand=True, padx=12, pady=10)
            left = tk.Frame(main, bg=PANEL, highlightbackground=BORDER, highlightthickness=1)
            left.pack(side="left", fill="both", expand=True)
            self.fig = Figure(figsize=(9, 5.5), dpi=100, facecolor=PANEL)
            self.canvas = FigureCanvasTkAgg(self.fig, master=left)
            self.canvas.get_tk_widget().configure(bg=PANEL, highlightthickness=0)
            self.canvas.get_tk_widget().pack(fill="both", expand=True)
            tb = NavigationToolbar2Tk(self.canvas, left)
            try:
                tb.config(background=PANEL)
                for w in tb.winfo_children():
                    try:
                        w.config(background=PANEL)
                    except tk.TclError:
                        pass
            except Exception:
                pass

            right = ttk.Frame(main, width=360)
            right.pack(side="right", fill="y", padx=(10, 0))
            cols = ("cell", "uvp", "ovp", "delta")
            self.info_lbl = tk.Label(right, bg=BG, fg=MUTED, justify="left", anchor="w",
                                     font=("Consolas", 8), text="")
            self.info_lbl.pack(side="bottom", anchor="w", fill="x", pady=(6, 0))
            self.tree = ttk.Treeview(right, columns=cols, show="headings", height=24)
            for c, t, w in (("cell", "CELL", 68), ("uvp", "UVP (V)", 88),
                            ("ovp", "OVP (V)", 88), ("delta", "\u0394 (V)", 88)):
                self.tree.heading(c, text=t)
                self.tree.column(c, width=w, anchor="center")
            self.tree.tag_configure("lo", foreground=COL_UVP)
            self.tree.tag_configure("hi", foreground=COL_OVP)
            self.tree.tag_configure("total", foreground=ACC)
            self.tree.tag_configure("vp", foreground=FG)
            self.tree.tag_configure("vok", foreground=ACC)
            self.tree.tag_configure("vbad", foreground=AMBER)
            tsb = ttk.Scrollbar(right, orient="vertical", command=self.tree.yview)
            self.tree.configure(yscrollcommand=tsb.set)
            self.tree.pack(side="left", fill="both", expand=True)
            tsb.pack(side="left", fill="y")

            self.draw_empty()

        # ---------------- file (dibaca di thread terpisah) ----------------
        def busy(self, on, text=None):
            try:
                self.root.config(cursor="watch" if on else "")
                self.btn_open.state(["disabled"] if on else ["!disabled"])
            except Exception:
                pass
            if text:
                self.status.config(text=text)

        def open_file(self):
            p = filedialog.askopenfilename(
                title="Pilih file data ageing (.CDS)",
                filetypes=[("CDS data", "*.cds *.CDS"), ("Semua file", "*.*")])
            if not p:
                return
            self.busy(True, "Membaca %s ..." % os.path.basename(p))

            def work():
                res, err = None, None
                try:
                    if is_sqlite(p):
                        res = ("sqlite", read_cds_sqlite(p))
                    else:
                        res = ("text", parse_cds(p))
                except Exception as e:
                    err = e
                self.root.after(0, lambda: self.on_loaded(p, res, err))
            threading.Thread(target=work, daemon=True).start()

        def on_loaded(self, p, res, err):
            self.busy(False)
            if err is not None:
                self.status.config(text="Gagal membaca file.")
                messagebox.showerror("Gagal membaca file", str(err))
                return
            try:
                kind, data = res
                if kind == "sqlite":
                    ds, delim = data, "SQLite"
                else:
                    cell_idx, complete, soc_idx, time_idx = auto_detect(data["headers"])
                    if not complete:
                        m = MapDialog(self.root, data["headers"], cell_idx, soc_idx).show()
                        if not m:
                            self.status.config(text="Pembacaan dibatalkan.")
                            return
                        cell_idx, soc_idx = m
                    ds, delim = build_dataset(data, cell_idx, soc_idx, time_idx), data["delim"]
                segs = build_segments(ds)
            except Exception as e:
                messagebox.showerror("Gagal membaca file", str(e))
                return
            self.ds, self.delim, self.segs = ds, delim, segs
            self.file_name = os.path.basename(p)
            self.file_lbl.config(text="%s   (%d rekaman)" % (self.file_name, len(ds["cells"])))
            self.mode_var.set("soc" if ds["soc"] is not None else "volt")
            self.analyze()

        def analyze(self):
            if not self.ds:
                return
            try:
                uvp, ovp, used = analyze_core(
                    self.ds, self.mode_var.get(), self.tol_var.get(),
                    self.uvp_v.get(), self.ovp_v.get(), self.gap_var.get(),
                    PICKS.get(self.pick_var.get(), "extreme"))
            except tk.TclError:
                messagebox.showerror("Pengaturan", "Nilai pengaturan tidak valid.")
                return
            self.used_mode = used
            if used == "soc":
                self.lab_u, self.lab_o = "UVP (SOC 0%)", "OVP (SOC 100%)"
            else:
                self.lab_u = "UVP (cell min \u2264 %.2f V)" % self.uvp_v.get()
                self.lab_o = "OVP (cell max \u2265 %.2f V)" % self.ovp_v.get()
            self.uvp_ev, self.ovp_ev = uvp, ovp
            self.cycles = sorted(set(uvp) | set(ovp))
            self.ev_values = [ALL_LABEL] + ["Cycle %d" % c for c in self.cycles]
            self.ev_cb["values"] = self.ev_values
            self.event_var.set(self.ev_values[1] if self.cycles else self.ev_values[0])
            has_cyc = bool(self.ds.get("cycle"))
            note = ""
            if self.mode_var.get() == "soc" and used == "volt":
                note = "  [SOC tidak ada di file -> memakai filter tegangan]"
            ds = self.ds
            if ds.get("header_line"):
                note += "  [header lengkap di baris %d]" % ds["header_line"]
            sk_rec, sk_st = ds.get("skipped_records") or 0, ds.get("skipped_steps") or []
            if sk_rec or sk_st:
                note += "  [filter header: %d rekaman awal dibuang%s]" % (
                    sk_rec, ", step %s dilewati" % ",".join(map(str, sk_st)) if sk_st else "")
            if ds.get("guessed_steps"):
                note += "  [peringatan: header step %s ditebak]" % ",".join(map(str, ds["guessed_steps"]))
            if ds.get("source") == "sqlite":
                if ds.get("header_level") == "full":
                    note += "  [header penuh: 23 cell + volt + kapasitas + suhu]"
                else:
                    note += "  [header penuh tidak ada -> hanya header 23 cell]"
            self.status.config(text="UVP: %d cycle | OVP: %d cycle | mode: %s | kolom Cycle: %s | "
                                    "sumber: %s%s" % (
                len(uvp), len(ovp), "SOC" if used == "soc" else "Tegangan",
                "dari file" if has_cyc else "tidak ada (urut event)", self.delim, note))
            if not uvp and not ovp:
                messagebox.showwarning(
                    "Tidak ada data", "Tidak ada baris UVP maupun OVP yang cocok.\n"
                    "Coba naikkan toleransi SOC atau gunakan filter tegangan.")
            self.refresh()

        def step_cycle(self, d):
            if not self.cycles:
                return
            vals = self.ev_values
            try:
                i = vals.index(self.event_var.get())
            except ValueError:
                i = 0
            i = max(0, min(len(vals) - 1, i + d))
            self.event_var.set(vals[i])
            self.refresh()

        # ---------------- data terpilih ----------------
        def ev_info(self, kind, row):
            ds = self.ds
            if row is None:
                return "%s: -" % kind
            t = ds["times"][row] if ds["times"] else "-"
            sc = "%.1f" % ds["soc"][row] if ds["soc"] and not math.isnan(ds["soc"][row]) else "-"
            extra = ""
            if ds.get("steps"):
                extra = ", step %d, I=%.2fA" % (ds["steps"][row], ds["current"][row])
            lab = "rekaman" if ds.get("source") == "sqlite" else "baris"
            return "%s: %s #%d%s\n     SOC %s | %s" % (kind, lab, ds["linenos"][row], extra, sc, t)

        def row_totals(self, row):
            """(jumlah 23 cell, Vpack valid atau None) pada satu rekaman."""
            if row is None:
                return None, None
            vp = self.ds.get("vpack")
            v = vp[row] if (vp and valid_v(vp[row])) else None
            return sum(self.ds["cells"][row]), v

        def current(self):
            sel = self.event_var.get()
            cells = self.ds["cells"]

            def avg(rows):
                if not rows:
                    return None
                return [mean(cells[r][c] for r in rows) for c in range(N_CELLS)]

            def avg_tv(rows):
                """Rata-rata (jumlah cell, Vpack) dari beberapa rekaman."""
                if not rows:
                    return None, None
                tv = [self.row_totals(r) for r in rows]
                vp = [v for _, v in tv if v is not None]
                return mean(t for t, _ in tv), (mean(vp) if vp else None)
            if sel.startswith("Semua"):
                self.sel_cycle = None
                self.tot_u, self.vp_u = avg_tv(list(self.uvp_ev.values()))
                self.tot_o, self.vp_o = avg_tv(list(self.ovp_ev.values()))
                return (avg(list(self.uvp_ev.values())), avg(list(self.ovp_ev.values())), sel,
                        "Rata-rata dari %d cycle UVP dan %d cycle OVP" %
                        (len(self.uvp_ev), len(self.ovp_ev)))
            k = int(sel.split()[1])
            self.sel_cycle = k
            ur, orr = self.uvp_ev.get(k), self.ovp_ev.get(k)
            self.tot_u, self.vp_u = self.row_totals(ur)
            self.tot_o, self.vp_o = self.row_totals(orr)
            return (cells[ur] if ur is not None else None,
                    cells[orr] if orr is not None else None, sel,
                    self.ev_info("UVP", ur) + "\n" + self.ev_info("OVP", orr))

        def verify(self):
            """Bandingkan jumlah 23 cell (TOTAL) dengan Vpack pada rekaman yang sama."""
            try:
                tol = float(self.vtol_var.get())
            except Exception:
                tol = 1.0

            def diff(t, v):
                return (t - v) if (t is not None and v is not None) else None

            def stat(x):
                return None if x is None else ("OK" if abs(x) <= tol else "CEK")
            du, do_ = diff(self.tot_u, self.vp_u), diff(self.tot_o, self.vp_o)
            return {"tol": tol, "du": du, "do": do_, "su": stat(du), "so": stat(do_)}

        # ---------------- kapasitas & suhu ----------------
        def captemp_for(self, k):
            """Hasil capacity_temperature untuk cycle k (None = rata-rata semua cycle)."""
            if not self.ds or not self.segs:
                return None
            if k is None:
                return aggregate_captemp([
                    capacity_temperature(self.ds, self.segs, self.uvp_ev.get(c), self.ovp_ev.get(c))
                    for c in self.cycles])
            return capacity_temperature(self.ds, self.segs, self.uvp_ev.get(k), self.ovp_ev.get(k))

        def update_captemp(self, label):
            res = self.captemp_for(self.sel_cycle)
            if res is None:
                for v, s in zip(self.ct_val, self.ct_sub):
                    v.config(text="-")
                    s.config(text="tidak tersedia di file ini")
                self.ct_title.config(text="KAPASITAS & SUHU")
                return
            if self.sel_cycle is None:
                self.ct_title.config(text="KAPASITAS & SUHU  \u00B7  RATA-RATA %d CYCLE" % res["n"])
                sub = "rata-rata %d cycle" % res["n"]
                sub_t = "gabungan %d cycle" % res["n"]
                s_chg = s_dch = sub
                s_tc = s_td = sub_t
            else:
                self.ct_title.config(text="KAPASITAS & SUHU  \u00B7  %s" % label.upper())
                ovp_rec = ""
                if res["ovp_row"] is not None:
                    ovp_rec = "  \u00B7  OVP #%d" % self.ds["linenos"][res["ovp_row"]]
                s_chg = ("step %s%s" % (fmt_steps(res["steps_chg"]), ovp_rec)
                         if res["steps_chg"] else "tidak ada step charge")
                s_dch = ("step %s%s" % (fmt_steps(res["steps_dchg"]),
                                        "  \u00B7  PARSIAL" if res["dchg_partial"] else "")
                         if res["steps_dchg"] else "tidak ada step discharge")
                s_tc = "step %s" % fmt_steps(res["steps_chg"]) if res["steps_chg"] else " "
                s_td = "step %s" % fmt_steps(res["steps_dchg"]) if res["steps_dchg"] else " "
            self.ct_val[0].config(text=fmt_ah(res["cap_chg"]))
            self.ct_val[1].config(text=fmt_ah(res["cap_dchg"]))
            self.ct_val[2].config(text=fmt_rng(res["t_chg"]))
            self.ct_val[3].config(text=fmt_rng(res["t_dchg"]))
            for s, t in zip(self.ct_sub, (s_chg, s_dch, s_tc, s_td)):
                s.config(text=t)

        # ---------------- tampilan ----------------
        def refresh(self):
            if not self.ds:
                return
            u, o, label, info = self.current()
            self.draw(u, o, label)
            su = summarize(u) if u else None
            so = summarize(o) if o else None
            self.tree.delete(*self.tree.get_children())
            for c in range(N_CELLS):
                a = "%.4f" % u[c] if u else "-"
                b = "%.4f" % o[c] if o else "-"
                d = "%.4f" % (o[c] - u[c]) if (u and o) else "-"
                tag = ()
                if su and su["min_cell"] == c + 1:
                    tag = ("lo",)
                elif so and so["max_cell"] == c + 1:
                    tag = ("hi",)
                self.tree.insert("", "end", values=(c + 1, a, b, d), tags=tag)
            f3 = lambda x: "%.3f" % x if x is not None else "-"
            g3 = lambda x: "%+.3f" % x if x is not None else "-"
            dd = lambda x, y: f3(y - x) if (x is not None and y is not None) else "-"
            vf = self.verify()
            bad = "CEK" in (vf["su"], vf["so"])
            self.tree.insert("", "end", tags=("total",), values=(
                "TOTAL", f3(self.tot_u), f3(self.tot_o), dd(self.tot_u, self.tot_o)))
            self.tree.insert("", "end", tags=("vp",), values=(
                "VPACK", f3(self.vp_u), f3(self.vp_o), dd(self.vp_u, self.vp_o)))
            self.tree.insert("", "end", tags=("vp",), values=(
                "SELISIH", g3(vf["du"]), g3(vf["do"]), "(TOTAL-VPACK)"))
            self.tree.insert("", "end", tags=("vbad" if bad else "vok",), values=(
                "STATUS", vf["su"] or "-", vf["so"] or "-", "\u00B1%.1f V" % vf["tol"]))
            self.v_cycle.config(text=label.replace("Semua cycle (rata-rata)", "RATA-RATA").upper())
            self.v_umin.config(text="C%d \u00B7 %.3f V" % (su["min_cell"], su["min_v"]) if su else "-")
            self.v_uspr.config(text="%.0f mV" % su["spread_mv"] if su else "-")
            self.v_omax.config(text="C%d \u00B7 %.3f V" % (so["max_cell"], so["max_v"]) if so else "-")
            self.v_ospr.config(text="%.0f mV" % so["spread_mv"] if so else "-")
            parts = []
            if vf["su"]:
                parts.append("UVP " + vf["su"])
            if vf["so"]:
                parts.append("OVP " + vf["so"])
            self.v_vp.config(text=" \u00B7 ".join(parts) if parts else "-",
                             fg=(AMBER if bad else (ACC if parts else MUTED)))
            vinfo = ""
            if parts:
                vinfo = "\nVpack: selisih UVP %s V | OVP %s V (toleransi %.1f V)" % (
                    g3(vf["du"]), g3(vf["do"]), vf["tol"])
                if bad:
                    vinfo += "\n  CEK: pack mungkin terputus proteksi / data tidak sinkron"
            self.info_lbl.config(text=info + vinfo)
            self.update_captemp(label)

        def style_ax(self, ax):
            ax.set_facecolor(PANEL)
            for sp in ax.spines.values():
                sp.set_color(BORDER)
            ax.tick_params(colors=FG, labelsize=9)
            ax.xaxis.label.set_color(FG)
            ax.yaxis.label.set_color(FG)
            ax.grid(axis="y", color=BORDER, alpha=0.6, linewidth=0.6)
            ax.set_axisbelow(True)

        def draw_empty(self):
            self.fig.clear()
            self.fig.patch.set_facecolor(PANEL)
            ax = self.fig.add_subplot(111)
            ax.set_facecolor(PANEL)
            ax.text(0.5, 0.5, "Klik  'BUKA FILE .CDS'  untuk memuat data ageing",
                    ha="center", va="center", fontsize=13, color=MUTED)
            ax.axis("off")
            self.canvas.draw_idle()

        def _panel(self, ax, x, vals, name, color):
            self.style_ax(ax)
            if not vals:
                ax.text(0.5, 0.5, "Tidak ada data %s" % name, ha="center", va="center",
                        transform=ax.transAxes, color=MUTED)
                return
            ax.bar(x, vals, 0.92, color=color, alpha=0.16, zorder=1)       # efek glow
            bars = ax.bar(x, vals, 0.68, color=color, alpha=0.95, zorder=2)
            lo, hi = min(vals), max(vals)
            rng = max(hi - lo, 0.005)
            bars[vals.index(hi)].set_edgecolor("white")
            bars[vals.index(hi)].set_linewidth(1.8)
            bars[vals.index(lo)].set_hatch("//")
            bars[vals.index(lo)].set_edgecolor("white")
            ax.axhline(mean(vals), ls="--", lw=1, color=ACC, alpha=0.8, zorder=3)
            ax.set_ylim(lo - rng * 0.6, hi + rng * 0.6)
            for xi, v in zip(x, vals):
                ax.text(xi, v, "%.3f" % v, ha="center", va="bottom", fontsize=7,
                        rotation=90, color=FG, zorder=4)
            ax.set_title("%s   \u00B7   spread %.0f mV   \u00B7   garis putus = rata-rata" % (name, rng * 1000),
                         fontsize=10, color=color, loc="left")
            ax.set_ylabel("Tegangan (V)")

        def draw(self, u, o, label):
            self.fig.clear()
            self.fig.patch.set_facecolor(PANEL)
            x = np.arange(1, N_CELLS + 1)
            if self.split_var.get():
                axes = self.fig.subplots(2, 1, sharex=True)
                self._panel(axes[0], x, u, self.lab_u, COL_UVP)
                self._panel(axes[1], x, o, self.lab_o, COL_OVP)
                axes[1].set_xlabel("Nomor Cell")
                axes[1].set_xticks(x)
            else:
                ax = self.fig.add_subplot(111)
                self.style_ax(ax)
                w = 0.4
                top = 0
                for vals, off, col, lab in ((u, -w / 2, COL_UVP, self.lab_u),
                                            (o, w / 2, COL_OVP, self.lab_o)):
                    if not vals:
                        continue
                    ax.bar(x + off, vals, w * 1.25, color=col, alpha=0.14, zorder=1)   # glow
                    ax.bar(x + off, vals, w * 0.92, color=col, alpha=0.95, zorder=2, label=lab)
                    top = max(top, max(vals))
                    for xi, v in zip(x, vals):
                        ax.text(xi + off, v, "%.3f" % v, ha="center", va="bottom",
                                fontsize=6, rotation=90, color=FG, zorder=4)
                ax.set_ylim(0, top * 1.15 if top else 1)
                ax.set_xticks(x)
                ax.set_xlabel("Nomor Cell")
                ax.set_ylabel("Tegangan (V)")
                leg = ax.legend(loc="upper left", ncol=2, facecolor=PANEL2, edgecolor=BORDER)
                for t in leg.get_texts():
                    t.set_color(FG)
            self.fig.suptitle("KONDISI %d CELL  \u00B7  UVP vs OVP  \u00B7  %s" % (N_CELLS, label.upper()),
                              fontsize=11, color=ACC, fontweight="bold")
            try:
                self.fig.tight_layout(rect=(0, 0, 1, 0.95))
            except Exception:
                pass
            self.canvas.draw_idle()

        # ---------------- ekspor ----------------
        def need_data(self):
            if not self.ds or not (self.uvp_ev or self.ovp_ev):
                messagebox.showinfo("Info", "Muat file dan pastikan ada data UVP/OVP dulu.")
                return False
            return True

        def export_csv(self):
            if not self.need_data():
                return
            p = filedialog.asksaveasfilename(
                defaultextension=".csv", filetypes=[("CSV", "*.csv")],
                initialfile=os.path.splitext(self.file_name)[0] + "_UVP_OVP.csv")
            if not p:
                return
            cells = self.ds["cells"]

            def n3(v):
                return "" if v is None else "%.3f" % v

            def s3(v):
                return "" if v is None else "%+.3f" % v

            def n1(v):
                return "" if v is None else "%g" % round(v, 1)
            with open(p, "w", encoding="utf-8-sig", newline="") as f:
                f.write("Cycle,Cell,UVP_V,OVP_V,Delta_V,Cap_Charge_Ah,Cap_Discharge_Ah,"
                        "Temp_Charge_Min_C,Temp_Charge_Max_C,"
                        "Temp_Discharge_Min_C,Temp_Discharge_Max_C\n")
                for cy in self.cycles:
                    ur, orr = self.uvp_ev.get(cy), self.ovp_ev.get(cy)
                    u = cells[ur] if ur is not None else None
                    o = cells[orr] if orr is not None else None
                    ct = (capacity_temperature(self.ds, self.segs, ur, orr)
                          if self.segs else None)
                    if ct:
                        tail = ",".join((n3(ct["cap_chg"]), n3(ct["cap_dchg"]),
                                         n1(ct["t_chg"][0]) if ct["t_chg"] else "",
                                         n1(ct["t_chg"][1]) if ct["t_chg"] else "",
                                         n1(ct["t_dchg"][0]) if ct["t_dchg"] else "",
                                         n1(ct["t_dchg"][1]) if ct["t_dchg"] else ""))
                    else:
                        tail = ",,,,,"
                    for c in range(N_CELLS):
                        a = "%.4f" % u[c] if u else ""
                        b = "%.4f" % o[c] if o else ""
                        d = "%.4f" % (o[c] - u[c]) if (u and o) else ""
                        f.write("%d,%d,%s,%s,%s,%s\n" % (cy, c + 1, a, b, d, tail))
                    tu, vu = self.row_totals(ur)
                    to, vo = self.row_totals(orr)
                    dl = lambda x, y: n3(y - x) if (x is not None and y is not None) else ""
                    f.write("%d,TOTAL,%s,%s,%s,%s\n" % (cy, n3(tu), n3(to), dl(tu, to), tail))
                    f.write("%d,VPACK,%s,%s,%s,%s\n" % (cy, n3(vu), n3(vo), dl(vu, vo), tail))
                    f.write("%d,SELISIH,%s,%s,,%s\n" % (
                        cy, s3(tu - vu) if (tu is not None and vu is not None) else "",
                        s3(to - vo) if (to is not None and vo is not None) else "", tail))
            messagebox.showinfo("Ekspor", "Semua cycle tersimpan:\n" + p)

        def build_payload(self):
            u, o, label, _ = self.current()
            vf = self.verify()
            r4 = lambda x, n=3: round(x, n) if x is not None else None
            ct = self.captemp_for(self.sel_cycle)
            ct_payload = None
            if ct:
                ct_payload = {
                    "capacity_charge_ah": round(ct["cap_chg"], 3) if ct["cap_chg"] is not None else None,
                    "capacity_discharge_ah": round(ct["cap_dchg"], 3) if ct["cap_dchg"] is not None else None,
                    "capacity_discharge_partial": ct["dchg_partial"],
                    "temp_charge_c": list(ct["t_chg"]) if ct["t_chg"] else None,
                    "temp_discharge_c": list(ct["t_dchg"]) if ct["t_dchg"] else None,
                    "steps_charge": ct["steps_chg"],
                    "steps_discharge": ct["steps_dchg"],
                }
            return {
                "source_file": self.file_name,
                "generated_at": datetime.now().isoformat(timespec="seconds"),
                "selection": label,
                "cycle": self.sel_cycle,
                "unit": "V",
                "cells": [{"cell": c + 1,
                           "uvp": round(u[c], 4) if u else None,
                           "ovp": round(o[c], 4) if o else None}
                          for c in range(N_CELLS)],
                "uvp_summary": summarize(u) if u else None,
                "ovp_summary": summarize(o) if o else None,
                # TOTAL = jumlah 23 cell; VPACK = STRING_VOLT dari tester
                "total_voltage_uvp": r4(self.tot_u), "total_voltage_ovp": r4(self.tot_o),
                "vpack_uvp": r4(self.vp_u), "vpack_ovp": r4(self.vp_o),
                "vpack_check": {"tolerance_v": vf["tol"],
                                "diff_uvp": r4(vf["du"]), "diff_ovp": r4(vf["do"]),
                                "status_uvp": vf["su"], "status_ovp": vf["so"]},
                "capacity_temperature": ct_payload,
            }

        def api_dialog(self):
            if not self.need_data():
                return
            top = tk.Toplevel(self.root)
            top.title("Kirim ke API")
            top.configure(bg=BG)
            top.transient(self.root)
            top.grab_set()
            ttk.Label(top, text="URL endpoint (HTTP POST, JSON):").pack(anchor="w", padx=12, pady=(12, 0))
            url = tk.StringVar(value=self.cfg.get("api_url", ""))
            ttk.Entry(top, textvariable=url, width=60).pack(padx=12)
            ttk.Label(top, text="Bearer token (opsional, tidak disimpan):").pack(anchor="w", padx=12, pady=(8, 0))
            tok = tk.StringVar()
            ttk.Entry(top, textvariable=tok, width=60, show="*").pack(padx=12)

            def go():
                if not url.get().lower().startswith(("http://", "https://")):
                    messagebox.showerror("API", "URL harus diawali http:// atau https://", parent=top)
                    return
                self.cfg["api_url"] = url.get().strip()
                save_cfg(self.cfg)
                self.send_api(url.get().strip(), tok.get().strip())
                top.destroy()
            ttk.Button(top, text="KIRIM", command=go).pack(pady=12)

        def send_api(self, url, token):
            payload = self.build_payload()

            def work():
                try:
                    hdr = {"Content-Type": "application/json"}
                    if token:
                        hdr["Authorization"] = "Bearer " + token
                    req = urllib.request.Request(
                        url, data=json.dumps(payload).encode("utf-8"),
                        headers=hdr, method="POST")
                    with urllib.request.urlopen(req, timeout=20) as r:
                        msg = "Berhasil dikirim. HTTP %s" % r.status
                    self.root.after(0, lambda: messagebox.showinfo("API", msg))
                except Exception as e:
                    err = str(e)
                    self.root.after(0, lambda: messagebox.showerror("API gagal", err))
            threading.Thread(target=work, daemon=True).start()
            self.status.config(text="Mengirim data ke API...")

    try:
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    try:  # agar ikon tampil benar di taskbar Windows
        import ctypes
        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("battery.cell.analyzer")
    except Exception:
        pass
    root = tk.Tk()
    try:
        root.iconbitmap(resource_path("icon.ico"))
    except Exception:
        try:   # cadangan: ikon tertanam di dalam kode
            _img = tk.PhotoImage(data=ICON_PNG_B64)
            root.iconphoto(True, _img)
            root._icon_ref = _img
        except Exception:
            pass
    App(root)
    root.mainloop()


if __name__ == "__main__":
    run_gui()
