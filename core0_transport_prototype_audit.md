# Core0/D8 transport prototype audit

`Core0TransportProto.lean` compiles locally with `lake env lean` rc0.  After appending
`#print axioms`, both main theorems report exactly the official allowed axioms:

```text
'E19Core0TransportProto.core0_transport_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
'E19Core0TransportProto.core0_transport_state' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

The important positive result is the witness shape, not the proof length.  The theorem inputs:

```text
x : Fin 7 → Fin 13                  -- input vertices for the 7 incidence patterns
hxmem : x y ∈ A i ↔ i ∈ qOfRep y  -- exact incidence semantics
hxcover : union A covered by range x
```

and outputs a global vertex permutation whose images of the representative core0 blocks are exactly
the input blocks.  This validates the representative→input direction needed by compact-v10:

```text
core0Block i  ↦  A i
```

Private vertices are absent in core0, so this is the cleanest smoke test for the incidence half of
the transport layer.  Extension outside support is handled by Mathlib's
`Equiv.Perm.exists_extending_pair`; no manual complement bijection is needed.
