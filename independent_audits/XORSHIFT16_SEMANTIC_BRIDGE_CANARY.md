# Xorshift16 semantic/endpoint canary

Status: positive mathematical canary, not production integration.

Two blockers from the decision brief now have Lean evidence:

1. `Xorshift16InvariantKeyTest.lean` compiles rc0. It defines the exact multiplication-free
   round-4 key and proves:
   - `key4_image`: permutation invariance of the semantic key;
   - `key4_lt_rootBound_of_card_le`: the universal root bound for cardinality at most 11;
   - `inlineKey_eq_key4`: the endpoint-prefix inline text is definitionally exactly the
     semantic round-4 key.

   All three depend only on `[propext, Classical.choice, Quot.sound]`.

2. `XsEndpointShapeTest.lean` mechanically splices the exact xorshift16 endpoint prefix into
   the existing tree leaf endpoint shape with a conservative eight-digit upper bound
   `12345678`. It typechecks rc0 and the H body is **1977/2000 characters**.

This removes the arithmetic/permutation-invariance/endpoint-shape uncertainty for switching
keys. It does **not** solve scan backward no-omission, bitplane-to-Finset reflection,
candidate-group metadata binding, row reconstruction, or catalog regeneration.

Caveat: the invariant test file is a rapid adaptation of the modpoly proof scaffold and still
contains some inherited auxiliary declarations. Production should extract a minimal module.
