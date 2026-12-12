# Bucket31 declaration-level dead-code elimination audit (2026-12-13)

Status: production-shaped toy/architecture canary, not an Erdos19 proof.

## Result

The bucket31 scan/catalog endpoint proof was reduced from the mini-runtime inline proof
by using the transitive constant dependency closure of `B31PlaneAssembly.b31PlaneLeafEndpoint`
and then retaining only source declarations in that closure, with a conservative textual
overclosure for tactic/simp references that proof terms need not preserve.

Real `tools/check.sh` on the pruned file:

- verdict: `accepted`
- proof size: **139,373 bytes**
- times: lint 0.38 s, stage 1.32 s, imported-module build 3.82 s, final Lean 10.64 s,
  audit 0.05 s, total **16.35 s**
- axioms: exactly `[propext, Classical.choice, Quot.sound]`

Comparison with the previous mini-runtime result:

| version | bytes | total check time | final Lean |
|---|---:|---:|---:|
| scan mini-runtime | 294,711 | 23.21 s | 17.49 s |
| declaration-pruned | **139,373** | **16.35 s** | **10.64 s** |

This is a 52.7% byte reduction and 29.6% total-time reduction.

## Method warning

A first attempt at module-level pruning found 20/52 dependency-closure modules with zero
constants in the final theorem's recursive proof/type closure. Their source was about 88 KiB.
However, simply deleting those modules does **not** compile: retained modules still contain
unused declarations whose own dependencies point into the deleted modules. Correct DCE must
therefore be declaration-level, not merely module-level.

The prototype pruner retained 312 of 578 source declarations. This is conservative because
it keeps textual tactic references as well as logical proof-term dependencies. It is not yet
a general Lean source transformation tool; it relies on the simple top-level formatting of
these generated artifacts.

## Files

- `toy-scan-bucket31.R1.H1.pruned.lean`: exact accepted pruned proof.
- `CollectModuleConstantsTest.lean`: metaprogram used to recursively collect constants and
  their defining modules from the fully compiled unpruned endpoint.
- `prune_lean_decls.py`: prototype declaration-level pruner.

## Architectural implication

The earlier estimate that scan mini-runtime fixed cost is about 294 KiB was too pessimistic.
For this toy endpoint, the actual scan-side source footprint after declaration-level DCE is
about 139 KiB including bucket31-specific witness data. Production scan evidence still has a
different axis (insertion/candidate lanes rather than catalog representative lanes), and its
payload must be measured separately, but fixed scan/coloring overlap and fused-leaf capacity
estimates should be redone rather than extrapolated from module-level byte totals.
