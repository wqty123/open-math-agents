# Compact color certificate interface proposal

Date: 2026-12-12

## Recommendation

Use the compact certificate as the production witness input, then expand it
plane-natively inside Lean. Do not use the old explicit active-packed nibble
stream as the primary payload, and do not import the large `modCert` semantic
closure into every leaf.

The compact certificate is witness data only. Soundness comes from validating
the expanded object/color planes, not from trusting the compact bits.

## Exact certificate data

The full generated artifact is `target_cyclic_certificates.bin`:

```text
records: 7,157,240, one per canonical target row
current disk format: uint16 originalPermIndex + uint64 packed5bitBigColors
validated: 7,157,240 / 7,157,240, zero failures
sha256: 0bc39a61f98819c0596ab62bb0813f6d551571c7792350f0a4e7ede125a82a18
```

Only 475 distinct permutation indices occur. Frequency-ranked re-encoding is
therefore preferable:

```text
bits 0..8:    ranked permutation id (475-entry catalog)
bits 9..:     big-line colors, 4 bits each, in sorted row order
unused high bits: zero
```

For a row with `k` big lines the used payload is `9 + 4k` bits, at most 53 bits.
If the original 1264-entry catalog is retained instead, use 11 bits for the
permutation id and start big colors at bit 11, at most 55 bits. Either way one
row certificate fits one `u64`/`Nat` word.

## Permutation catalog encoding

The original permutation words use 5 bits per vertex because of legacy `pos`.
Every value is in `0..12`, so production should re-encode them as 13 nibbles:

```text
permWord = sum_{x=0}^{12} p[x] <<< (4*x)
```

Here `p[x]` is the position of original vertex `x` in the cyclic frame. The
475-entry ranked catalog needs only about 3.1KiB binary information or roughly
8-10KiB as hexadecimal Lean literals. The catalog itself is witness data; it
does not need a provenance theorem tying it back to D13MP002. It only needs to
consist of valid permutations and make the plane checker pass.

## Expansion semantics

Let the row's sorted big-line masks be `large[0..k-1]`, padded to 11 fixed big
slots with zero masks. Let the big colors be the certificate nibbles in the same
order, padded with zero.

For each fixed pair `(u,v)` in the standard order

```text
(0,1), (0,2), ..., (0,12), (1,2), ..., (11,12)
```

the pair is active exactly when no big-line mask contains both `u` and `v`.
If active, its object mask is `1<<<u ||| 1<<<v`; otherwise its object mask is
zero. Its color is

```text
(colorPerm[u] + colorPerm[v]) mod 13
```

where `colorPerm[x]` is the nibble `p[x]` from the selected permutation.
Inactive or covered pair slots must have zero object masks; their color planes
should also be zero for uniformity.

This is not an unverified modular-coloring assumption. It is a construction of
candidate explicit colors. The plane collision checker must still validate all
intersecting object pairs. In the 1000-row compatibility audit this expansion
matches the existing explicit active-packed certificates nibble-for-nibble in
1000/1000 rows.

## Validated ranked production artifact

The ranked encoding is no longer only a proposal. It has been generated and
validated for all rows:

```text
target_color_certificates_ranked_u64.bin
records: 7,157,240 u64 words
bit layout: bits 0..8 ranked permutation id, then 4-bit big colors from bit 9
maximum used width: 53 bits
validation: 7,157,240 / 7,157,240, zero failures
sha256: d32ad2013ab01be65db0a86bc1b788418f8a06960aa8af348b9c07e5057dbc96
compressed sha256: e724cc46567e9729f50ac4b25df62826793e5262893815261e5de6e8429135ac

ranked_cyclic_perms_u64.bin
records: 475 u64 words, each holding 13 permutation nibbles
sha256: dd977646b3f06f389ca8bc8ff501cb1a64af32467d61e3f845d9310675cf9733

ranked_cyclic_perms_hex.txt
sha256: 6105ad612f47d8228048ca4af9867ee4e8802c29ab309781b3e88e84c7d1d745
```

`validate_ranked_color_certs.cpp` checks the exact final u64 encoding, including
unused-high-bit zeroing, catalog permutation validity, big-line collisions, and
modular uncovered-pair conditions.

## Required Lean architecture

The leaf/chunk must satisfy the technical-advisor gate:

1. No per-lane concrete `Finset`, `Finset.insert`, `Fin.mk`, or list-of-Finsets
   construction in any `by decide` reduction path.
2. Certificate extraction, permutation-catalog lookup, modular addition, object
   derivation, collision checking, and membership checks must be plane-wise
   `Nat` bitwise operations.
3. Lane-local semantic reflection should go through a single abstract theorem
   of shape

   ```lean
   plane_check_sound :
     checkPlanes planes = true →
       ∀ lane < width, TargetProp (decodeState (extractLane planes lane))
   ```

   `decodeState` occurs only in the abstract logical bridge, never in kernel
   computation.
4. Use independent chunk lemmas for 512-1024 lanes and pure symbolic
   concatenation above them.
5. A 32-row semantic constructor sample must drop below 2s/1.2GB; current
   typed/lane extraction prototypes are far above that and cannot be scaled.

`BitplaneMod13.val4_mod13AddVec` is the correct shape for the modular addition
primitive, but it is only a primitive. The missing production pieces are
plane-native catalog mux, certificate field extraction, active-pair expansion,
and the final `plane_check_sound` endpoint.

## Payload estimate

For width 4096:

```text
row certificates: 4096 u64 words
binary information: about 28KiB worst case
hex literal source: about 70-80KiB
ranked permutation catalog: about 8-10KiB hex source
```

This leaves substantially more room under the 420KiB file cap than explicit
active-packed certificates. Row masks and scan/catalog witness data still need
their own budget and should ideally be shared with the scan/catalog leaf rather
than duplicated.
