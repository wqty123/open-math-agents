# Highclique endpoint shape audit (2026-12-11)

## Scope and limitation

The exact file `E19m/HighcliqueEndpointAdapter.lean` reportedly written by the main session is not
available to this audit session, to R1, or to the kernel/proofcert session.  This audit therefore
compares the two endpoint **interfaces** directly:

- master-side `Order6HighcliqueH4Interface.HighcliqueExactSupportEndpoint`;
- packaged proofcert theorem
  `E19HighcliqueTerminalEnumerationCertified.coverProperColoring_highclique_exact_support`.

No final verdict on the unseen adapter file itself is made here.

## Parameter-order comparison

The packaged theorem has exactly the same parameter order as the master endpoint:

| position | master endpoint | packaged theorem | verdict |
|---|---|---|---|
| 1 | `T : ℕ` | `T : ℕ` | exact |
| 2 | `L C : Finset (Finset (Fin 13))` | same | exact |
| 3 | `C.card = 6` | `hC : C.card = 6` | exact |
| 4 | `C ⊆ L.filter fun b => 3 ≤ b.card` | same | exact |
| 5 | `∀ a ∈ L, 2 ≤ a.card` | same | exact |
| 6 | large-family linearity | same | exact |
| 7 | large blocks have `3≤card∧card≤5` | same | exact |
| 8 | choose-cost sum ≤23 | `familyCost ... ≤23` | definitionally exact |
| 9 | support cardinal equality `...card = T` | `familySupport ... .card = T` | definitionally exact |
| 10 | `12 ≤ T` | same | exact |
| 11 | pairwise `C` intersection card≤1 | same | exact, redundant but harmless |
| 12 | pairwise `C` intersections nonempty | same | exact |

## Definitional equality of cost/support

`E19SupportReachability.excessCost` is

```lean
def excessCost (a : Finset (Fin 13)) : ℕ := a.card.choose 2 - 1
```

and `E19HighcliqueLegality.familyCost` is

```lean
def familyCost (W : Finset (Finset (Fin 13))) : ℕ := ∑ a ∈ W, excessCost a
```

so `familyCost (L.filter fun b => 3 ≤ b.card)` unfolds exactly to the master-side choose-cost sum.
No strengthening, weakening, rounding, or `/2` cost variant remains at this interface.

`familySupport` is

```lean
def familySupport (W : Finset (Finset (Fin 13))) : Finset (Fin 13) := W.biUnion id
```

so its cardinal equality to `T` unfolds exactly to the master-side support equality.  In particular,
this is an equality `support.card = T`, not merely a lower bound.  The `12 ≤ T` argument is separate.

## Conclusion shape

The master endpoint conclusion is

```lean
∃ c : L → Fin 13, ∀ A B : L, A ≠ B →
  (A.val ∩ B.val).Nonempty → c A ≠ c B
```

`CoverProperColoring L` in `TerminalColoringBridge` is the same existential up to the synonymous
subtype projection spelling `.val`/`.1`.  Thus there is no semantic weakening in the conclusion.

## Missing or additional hypotheses

The packaged theorem does **not** require pair coverage, reachability, catalog membership, or any
terminal/certificate hypothesis as an input.  Those are proved internally in the proofcert closure.
It also does not require support13; it covers both support12 and support13.  Therefore using it to
prove either the original master endpoint or the narrower support13 endpoint is not a strengthening
of assumptions.

`hlinC` is redundant given `hlinL` and `hsub`, but it is already present in both interfaces, so it is
not an adapter mismatch.

## Dependency/circularity static check

`Order6HighcliqueH4Interface` imports only the lowclique bridge chain (`Order8LowcliqueH4Bridge`),
not the highclique terminal enumeration.  The highclique proofcert modules do not import
`Order6HighcliqueH4Interface`.  Consequently an adapter leaf importing both sides introduces no
circular dependency.  This is a static import-shape check, not a compile verdict on the unseen file.

## Expected correct adapter proof shape

The correct adapter should be essentially:

```lean
intro T L C hC hsub hsize hlin hsizeLarge hcost hsupport hT12 hlinC hpairC
exact E19HighcliqueTerminalEnumerationCertified.coverProperColoring_highclique_exact_support
  T L C hC hsub hsize hlin hsizeLarge hcost hsupport hT12 hlinC hpairC
```

possibly preceded by `unfold`/`change` for `CoverProperColoring`, `familyCost`, and `familySupport`.
For the support13-restricted endpoint, the only additional step should be `T = 13 → 12 ≤ T` by
`omega`.

## Audit verdict

No interface mismatch is visible between the packaged theorem and the master endpoint.  The exact
adapter file nevertheless remains unaudited because it is unavailable.  The remaining required check
is a direct compile plus `#print axioms` of the exact adapter file against the complete proofcert
closure; until then, do not treat adapter integration as independently verified.
