# SF-DEL1 Lean kernel prototype audit

Independent recheck of `SFDel1KernelProto.lean` with an appended `#print axioms` command:

```text
rc0
'sfDel1_valid' does not depend on any axioms
```

The prototype therefore genuinely validates the 97 positive small-factor rows and 872 deletion
clique-cover witnesses inside the Lean kernel.

## Encoding audit

The arithmetic encoding is sound for the claimed finite semantics:

- `pairIndex i j = j*(j-1)/2+i` matches the upper-triangle bit packing for `i<j`;
- masks are pairwise disjoint, so `unionMasks = sum` equals bitwise union;
- `fullMinus n v = 2^n-1-2^v` is the vertex mask of `V\{v}` for `v<n`;
- every witness class is checked to have size at least2 and to be a clique of complement `H`;
- exact union plus disjointness proves the classes partition `V(H)\{v}`.

Using range64 in pairwise disjointness is conservative but harmless because all rows have `n≤10`.

## Scope caveats

- This kernel artifact validates positive rows only; it does not prove abstract or geometric
  completeness.
- Rows are connected-complement/indecomposable small join factors.  Catalogs such as the order9
  exact5 list must not be described as unrestricted exact-critical censuses.
- The representation is computational `Nat`/`List` data, not yet Mathlib graph theory.  A bridge
  still has to interpret these checks as colorings/clique covers of `SimpleGraph` objects.
- `decide` is kernel-checked here and axiom-free, but memory/time will not scale directly to large
  census artifacts.
