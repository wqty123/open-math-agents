# Need-guarded scan coverage interface (2026-12-13)

`NeededScanCoverage.lean` compiles rc0 with axioms exactly
`[propext, Classical.choice, Quot.sound]`.

It supplies the missing shard-local scan logic:

- `all_needed_valid_certified_of_stepClosed`
- `needed_certOrbit_stepClosed`
- `all_needed_valid_certOrbit_of_scanStep`

Unlike the older global scan closure theorem, these only require insertion closure when
the insertion child satisfies an abstract `Needed` predicate.  `Needed` is required to be
permutation-invariant and hereditary under deleting the chosen maximal line.  In production
it should be the orbit/ancestor closure of the shard's terminal rows (or a computable finite
witness membership predicate extending that closure).

This avoids the false requirement that each shard certify all forward siblings of its
internal states.  Extra states and edges remain harmless; scan/catalog evidence is still
untrusted because every edge is revalidated, but the proof obligation is now shard-local.

This file is an interface artifact, not itself a production shard proof.
