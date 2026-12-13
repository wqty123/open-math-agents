# Xorshift16 independent 237 review

This is an independent corroboration of the semantic bridge in
`XORSHIFT16_SEMANTIC_BRIDGE_CANARY.md`, not a replacement for it.

Results:

```text
Xorshift16InvariantKeyIndependent237.lean: rc0
#print axioms Xorshift16InvariantKey.key_image:
[propext, Classical.choice, Quot.sound]
Xorshift16KeyEval20Test.lean: rc0
20/20 random mask-family Lean #eval outputs exactly match the Python reference
```

Files:

- `Xorshift16InvariantKeyIndependent237.lean`: independently regenerated round-4 key and
  permutation-invariance scaffold from the modpoly proof template.
- `Xorshift16KeyEval20Test.lean`: endpoint-shaped inline key evaluator applied to 20 random
  mask families; it uses a typed wrapper only in the test harness, not in the endpoint text.
- `xorshift16_key_expected20.txt` / `xorshift16_key_lean20.out`: exact reference/Lean outputs;
  the files are byte-identical.

Two sample keys also cross-checked manually:

```text
[7,56,73,448,1537,6145] -> 14085415
[7,56,73,100,138,145,289,448,530,1537,6152] -> 14368739
```

Caveats: the invariant file is a quick scaffold and keeps the historical `key64` name although
the modulus is now `2^16`; production should use the kernel-side minimized semantic module. This
review does not address scan backward no-omission, bitplane-to-Finset reflection, row
reconstruction, or candidate-group metadata binding.
