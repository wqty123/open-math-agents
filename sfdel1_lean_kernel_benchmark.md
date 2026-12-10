# SF-DEL1 Lean kernel validation benchmark

## Result

The 97-row SF-DEL1 deletion-witness artifact was embedded directly as Lean data and checked by `decide`.

```text
rows:                  97
deletion witnesses:   872
Lean source size:  17.4 KiB
compile/check:       rc0
runtime:            12.6 s
peak memory:        1.67 GB
axioms:             none
```

Final theorem:

```lean
theorem sfDel1_valid : allSfRowsValid = true := by decide
```

Files:

- `SFDel1KernelProto.lean` — generated arithmetic-bitvector kernel prototype
- `make_sfdel1_lean.py` — generator from `sfdel1_small_factors.bin`
- `sfdel1_small_factors.bin` — input artifact

## Bitwise-vs-arithmetic encoding

An initial implementation using `Nat.testBit`, `Nat.land`, and `Nat.lor` checked successfully faster:

```text
bitwise version: about8.15s / 1.30GB
```

but `#print axioms sfDel1_valid` reported `[propext]`. The dependency already appears for small `Nat.land`/`Nat.testBit` computations. Replacing bitwise operations with arithmetic definitions avoids it:

```lean
def arithBit (x i : Nat) : Bool := (x / (2 ^ i)) % 2 == 1
def unionMasks (ms : List Nat) : Nat := ms.sum
```

and using explicit disjointness rather than `land`. The arithmetic version is slower but axiom-free.

## Interpretation

This shows the SF-DEL1 validation layer is genuinely kernel-checkable at small cost. It does not solve completeness: the embedded rows are positive geometric factor types extracted externally. The kernel proof validates only the deletion clique-cover witnesses for those rows.

## Formalization caveats

- The current representation is proof-of-concept `Nat`/`List` computation, not yet integrated with Mathlib graph types.
- Memory is high relative to data size because `decide` evaluates list/natural arithmetic in the kernel. This is acceptable for 7.5KiB SF-DEL1, but the same style will not scale to the 167k-row USC1 census.
- Structure fields must be declared separately in Lean (`n : Nat`, `k : Nat`, `adj : Nat`); multi-field binder syntax caused inference errors in the prototype.
