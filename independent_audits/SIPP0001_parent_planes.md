# SIPP/SIPQ size-intersection parent-plane artifacts

Status: generated from the independently validated `SICM0001` replay and inverse-validated exactly.

## Motivation

For fixed `(level,candidate_size)`, the SI active scan filter depends only on parent cost and maximum line size, not on the candidate mask.  Consequently every candidate of that size reuses exactly the same parent-row sequence.  The full scan lane domain of 231,703,329 lanes collapses to only 661,684 distinct parent rows grouped by `(level,size)`.

## SIPP0001 row table

Files:

```text
sipp0001_rows.bin.xz
raw size   31,760,896 bytes = 64 + 48*661,684
raw sha256 07b89cf75fe5c5e47f1a8863a86e692933a19f9cc1da724fbb3ab83eb75bee95
xz sha256  1c8dec4e3ae29ee113d8beb3646026011d60837a38bacaabcd459d1cf15d9af0

sipp0001_groups.csv
sha256 ff1cfdc3ffc0688d865da6c54230538326e661010d9b163365a94e91fe5f3334
```

Header:

```text
0   8 bytes ASCII "SIPP0001"
8   u32le total rows = 661684
12  u32le group count = 33
16  zero padding through byte63
```

Rows are fixed 48 bytes:

```text
0   u32le parent state index in SICM first-discovery order
4   u8 parent cost
5   u8 parent maximum line size
6   u8 parent level/line count
7   zero
8   eleven u16le line masks, zero-padded after the first level entries
30  eleven u8 intersection counts, zero-padded; only low 4 bits are needed
41  u8 maxbase for the containing group's candidate size
42  u16le ismax bitmask; bit i marks a tied maximum-base line of that size
44  u16le tied count
46  zero padding to 48
```

For group `(lev,sz)`, a parent row is present exactly when

```text
sz >= parent maxsize AND parent cost + cost(sz) <= 23
```

Therefore group rows are precisely the scan lanes of every candidate batch with that `(lev,sz)`.  Group CSV columns:

```text
lev,sz,start,rows,candidates,scan_lanes
```

The groups are contiguous in row order.  Independent semantic validation found:

```text
row semantic errors       0
group-start errors        0
sum scan_lanes            231,703,329
batch/group mismatches    0 across all 25,168 batches
```

## SIPQ0001 bitplane table

File: `sipq0001_parentplanes.bin.xz`

```text
raw size   22,570,072 bytes
raw sha256 9409d22c6e82c302f0941cee6dcc0b3231f2b9bcb32582c417342069a26891a8
xz sha256  d283a9c6944a5bb98e6de0613a438b693c21dc6fba0fed5b4a44c807dc0d3bf7
rows       661,684
width      761,856 padded lanes
chunks     186
planes     237 per chunk
```

Header:

```text
0   8 bytes ASCII "SIPQ0001"
8   u32le rows
12  u32le groups
16  u32le padded width
20  u32le bits/planes per chunk = 237
24  u32le chunk count = 186
28  zero header padding through byte87
```

Layout order is group order, then 4096-lane chunks inside each group, then 237 contiguous 512-byte bitplanes inside each chunk.  Padding rows are zero.

Plane-bit map:

```text
0..22       parent state index
23..27      parent cost
28..30      parent maximum line size
31+13i+x    line i contains vertex x       (31..173)
174+4i+z    line i intersection count bit z (174..217)
218..221    maxbase
222..232    ismax bitmask bits 0..10
233..236    tied count
```

The independent C++ inverse decoder reconstructed all 661,684 rows with exactly zero errors.  During development this checker caught the initially too-narrow two-bit maxsize field; the frozen format uses three bits as above.
