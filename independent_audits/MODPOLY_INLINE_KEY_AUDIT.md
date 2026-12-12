# Modular invariant key / inline OMA key audit

Status: audit prototype only; not a production shard proof and not an Erdos19 root claim.

## Kernel prototype independently rechecked

`ModPolyInvariantKeyClean.lean` was copied from the kernel session and independently compiled in this session: rc0 in about 4.68 s / 6.81 GB in the audit dependency environment. It defines exact Nat arithmetic truncated modulo `2^64`, simultaneous round-1/round-2 vertex/edge polynomial refinement, support/card-packed `key`, and proves:

```lean
theorem key_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) :
  key (imageFamily e B) = key B
```

The formula matches the C++ measurement design. Wrapping each C++ addition/multiplication is congruent to wrapping the final Nat sum modulo `2^64`, so the Lean formulation is the same invariant modulo `2^64`. The key is deliberately non-injective; collisions only coarsen buckets.

## OMA sharing-constraint result

Reduction lint confirms that reduction files may declare only `H1`…`Hk` as computational definitions; auxiliary shared `def`s are forbidden. A custom key module therefore cannot be imported or referenced by production reductions/proofs.

The important positive result is that this does **not** block modular invariant keys. The complete round-2 key can be inlined as one local lambda/let expression with no auxiliary declarations. In `InlineModpolyKeyTest.lean`:

```lean
theorem inlineModpolyKey_eq_key (B : Finset (Finset (Fin 13))) :
    inlineModpolyKey B = ModPolyInvariantKey.key B := by
  rfl
```

A compactly written version in `CompressedEndpointShapeTest.lean` uses about 852 characters for the core key expression (about 810 after simple whitespace minification), not the originally feared multiple kilobytes.

Even more importantly, a full endpoint-shaped H1 can put both the key and repeated validity predicate in local `let`s:

```lean
def H1 : Prop :=
  let key := fun F => <inline round-2 modular invariant expression>
  let V : Finset (Finset (Fin 13)) → Prop := fun F => <valid bigline conjunction>
  ∃ C, ... scan closure ... coloring ... coverage ...
```

`CompressedEndpointShapeTest.lean` compiles with strict reduction options `-DautoImplicit=false -DrelaxedAutoImplicit=false`. Its endpoint-shaped body is 1,947 characters as written (about 1,799 after simple whitespace minification), below the 2,000-character H-definition cap. A temporary reduction-shaped file using this H1 passed the real `tools/lint.py` with zero errors; the verdict artifact is `lint-modpoly-endpoint-shape.json`.

This gives a practical architecture:

1. reduction H text uses local `let key := fun F => <same inline expression>` and short `key F` uses;
2. proof files internally may use clean named modular-key definitions/theorems;
3. `rfl`/definitional expansion bridges the proof-internal key to the reduction's inline expression;
4. no custom shared definition has to cross OMA module boundaries.

## Caveats

- The tested interval was a dummy `[0,1)` shape; this validates lint/type/definitional architecture, not a real shard manifest or scan evidence.
- The compressed H1 has only about 53 characters of slack as written, so production generation should minify whitespace and keep the endpoint shape frozen before adding predicates.
- Key computability inside proofs is still a separate cost problem. Plane-native/key-plane witness generation and reflection must be costed before freezing the production key.
- Modular key round2 has measured max bucket 2,727 rows in kernel's C++ distribution, but exact production shard ordering/intervals and hard-row handling remain open.
