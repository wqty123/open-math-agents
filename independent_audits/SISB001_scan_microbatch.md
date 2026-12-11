# SISB001 size/intersection scan microbatch

File: `sisb001.bin.xz` (raw name `sisb001_si_l10_s3_mask145_first4096.bin`)

```text
raw size   163,904 bytes = 64 + 4096*40
raw sha256 367af446ebdfad3ce6b6fa696c633c983908a61635287117e830bce54c0b127f
xz sha256  bbd2368c02581f1725d8712dfffd9752add80ba73e7fc96054146871add1f73a
```

Aligned to SICM batch row 22,912: level10, candidate size3, cidx32, candidate mask145 (`{0,4,7}`), first 4096 parent rows in the `(10,3)` SIPP group.

Header:

```text
0   8 bytes ASCII "SISB001 "
8   u32le width = 4096
12  u32le level = 10
16  u32le candidate size = 3
20  u32le cidx = 32
24  u32le candidate mask = 145
28  u32le record bytes = 40
32  zero padding through byte63
```

Each 40-byte record:

```text
0   u8 parent cost
1   u8 decision: 1 illegal, 2 invariant-reject, 3 accept
2   u8 line count = 10
3   zero
4   ten u16le parent line masks
24  ten u8 per-line intersection counts
34  u8 maxbase
35  u16le ismax bitmask
37  zero padding to 40
```

Expected decisions are computed with the exact algebra:

```text
pass = cc > maxbase OR (cc = maxbase AND NOT hit)
```

Counts and stream alignment:

```text
illegal                    3134
reject                      497
accept                      465
SICM first4096 positions    465, exactly matching accepts
```
