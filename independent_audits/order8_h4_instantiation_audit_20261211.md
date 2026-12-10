# Erdos19 reduced-H4 → order8 lowclique endpoint instantiation audit

Date: 2026-12-11

## Scope disambiguation

Raw dense `R2.H2` is **not** directly instantiable into the order8 endpoint: it has no `55≤|L|`/cost≤23 hypothesis and no terminal support restriction.  The correct source leaf is the reduced finite high-block-count high-`m` full-support leaf `H4` in

```text
reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean, lines 8513-8541
```

with `n=13`, block size≤5, `55≤L.card`, `6≤|L_{≥3}|≤11`, and large-block support≥12.

## New Lean bridge

`proofs/Order8LowcliqueH4Bridge.lean`

```text
sha256: ecb1047c181878b83789dd98e35951181ad39327410fedac454e70dad86fdaae
compile: rc0
axioms: [propext, Classical.choice, Quot.sound]
sorry/native_decide/axiom: none
warnings: none in the final compile
```

It proves:

- `largeBlock_cost_le_23_of_card55`
- `largeBlock_support_eq_12_or_13`
- `six_le_card_of_isVertexCritical_finsetBlockGraph`
- `core_card_le_11_of_largeCost23`
- `critical_core_card_cases_of_largeCost23`
- `false_of_largeFamily_order8_of_existsVertexCriticalBlockCore`
- `false_of_largeFamily_order8_existsCriticalCore_of_h4finite`
- `color_of_largeFamily_order8_existsCriticalCore_of_exactH4`

It also retains the earlier universal-`hcardcrit` compatibility versions.

## Exact hypothesis-by-hypothesis instantiation

| endpoint input | derivation from reduced H4 | status |
|---|---|---|
| family `L` | the same `Finset (Finset (Fin 13))` | direct |
| ambient linearity `linear` | H4 hypothesis `∀ a b∈L, a≠b → (a∩b).card≤1`, restricted to large blocks inside `Order8LowcliqueOMAAdapter` | direct, compiled |
| large-block size `hlarge` | definitional filter membership in `largeBlocks L = L.filter (3≤card)` | direct, compiled in adapter |
| cost budget `hbudget` / cost≤23 | complete-linear pair counting gives `∑_{a∈L}(C(|a|,2)-1)+|L|=C(13,2)=78`; pair blocks have zero excess, so this is the large-block cost. `55≤|L|` implies cost≤23 | now formalized as `largeBlock_cost_le_23_of_card55` |
| support `hsupport` | H4 gives support≥12; every support element is one of the 13 ambient points, so support≤13; hence support=12∨13 | now formalized as `largeBlock_support_eq_12_or_13` |
| critical-core existence | if the large-block intersection graph is non-5-colorable, generic finite critical-core extraction gives an induced vertex-critical core | compiled in `Order8LowcliqueOMAAdapter` / `CriticalSubgraph` |
| order lower bound | vertex-critical degree≥5 forces at least6 vertices | now formalized as `six_le_card_of_isVertexCritical_finsetBlockGraph` |
| order upper bound | every large block costs at least2; cost≤23 forces any large-block core order≤11 | now formalized as `core_card_le_11_of_largeCost23` |
| critical order∈{6,7,8,9,10,11} | combine the two bounds | now formalized as `critical_core_card_cases_of_largeCost23` |
| ambient non-5-colorability `hnot5` | **not** a direct consequence of raw H4 | missing chromatic/case-split input |
| order8 core | not a consequence of H4; only one branch of the order split | missing except in the order8 branch |

### Important interface correction

The earlier strongest endpoint shape

```lean
hcardcrit : ∀ C, critical C → C.card = 8
```

is too strong for the real case split. A non-5-colorable graph may contain several critical cores of different orders. The correct order8 branch only needs **one extracted critical core** of order8.  The new preferred endpoint is therefore

```lean
false_of_largeFamily_order8_of_existsVertexCriticalBlockCore
```

and its exact-H4 coloring-facing form

```lean
color_of_largeFamily_order8_existsCriticalCore_of_exactH4
```

This existential version also does not need `hnot5` as a separate input: criticality of the supplied core already carries the relevant noncolorability internally. Ambient non-5-colorability is still needed upstream to guarantee that some critical core exists.

## Reduced-H4 exact instantiation theorem

`color_of_largeFamily_order8_existsCriticalCore_of_exactH4` uses the exact reduced-H4 hypotheses, including the peeled-core, pair-degree, and Theorem-C-shaped exclusions, plus only:

```lean
∃ C ⊆ largeBlocks L,
  IsVertexCritical (finsetBlockIntersectionGraph C) 5 ∧ C.card = 8
```

It then proves the H4 coloring conclusion. The extra H4 hypotheses are intentionally unused by this lane because the geometry is already contradictory; they remain relevant to the other chromatic/order branches.

## Critical-order case split status

| order | mathematical status | Lean/kernel status |
|---|---|---|
| 6 | a 5-vertex-critical order6 graph is complete, hence a `K6`/highclique case; impossible inside a strict lowclique/no-`K6` branch | `CriticalSmallOrder.lean` compiled; coordinator reports a finset-level pairwise-intersection version at handoff `ff423dbe7`; not yet integrated into one master case-split theorem |
| 7 | expected impossible already as pure graph theory: mindegree≥5 on7 vertices makes complement maxdegree≤1; two disjoint complement edges give a 5-coloring, otherwise deletion of a suitable vertex leaves `K6`, contradicting deletion 5-colorability | no compiled Lean proof yet; coordinator is working on it |
| 8 | geometrically contradictory under cost≤23/support12/13 | positive census/complement-scan chain compiled; new exact-H4 existential bridge compiled |
| 9 | external exact5/geometric catalog work exists, including the 228 connected-complement exact5 catalog and validated terminal geometry layers; this is context-sensitive and includes positive geometric realizations | no Lean/kernel endpoint or master integration |
| 10 | external `O10G1` binary certificate covers the fixed depth11 uniform-triple context; exactly6 terminal-feasible order10 types were independently replayed | binary certificate only; no Lean arithmetic-bit checker or semantic endpoint |
| 11 | external realization enumeration reports positive support12/13 geometries (`inputs144 positivegraphs144 covers266 uniquekeys149`); obstruction-only exclusion is therefore not plausible without using additional H4 side constraints | no Lean endpoint; likely needs constructive coloring/round-robin certificates rather than a False endpoint |

## Consequences / remaining gaps

1. `cost≤23` and support12/13 are no longer informal audit steps: they are compiled Lean bridges from the reduced-H4 assumptions.
2. The order8 branch is now precisely instantiable once upstream extraction reaches a core of order8.
3. The universal order8 critical-cardinality hypothesis should be retired in favor of the existential branch shape.
4. `hnot5` is a genuine chromatic branch split, not a direct H4 consequence. The complementary 5-colorable large-block lane still needs a full 13-coloring construction.
5. Orders9/10/11 are not yet closed in Lean. Because positive geometric realizations exist in the external audits, they should not automatically be treated as impossible geometries; the missing work is constructive coloring or a proof that the additional H4 peeled-core/NoMAF/sharp hypotheses exclude those realizations.
