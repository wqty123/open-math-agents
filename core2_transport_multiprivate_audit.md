# Core2 multi-private transport audit

`Core2IncidenceAudit.lean` compiles locally with `lake env lean` rc0.  It concatenates the
verified generic `IncidencePerm` layer with the concrete core2/solution10 representative:

```text
blocks [0,1,2] [0,3,4] [0,5,6] [1,3,5] [1,4,6,7] [2,3,6,8]
sizes 3,3,3,3,4,4; cost18; support9
private vertices: 7 in core block4, 8 in core block5
```

The smoke theorem is:

```lean
theorem core2_transport_multiprivate
    (inp : Fin 6 → Finset (Fin 13))
    (hcount : ∀ q : Finset (Fin 6),
      Fintype.card (typedVertices core2Block q) = Fintype.card (typedVertices inp q)) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (core2Block i).map σ.toEmbedding = inp i
```

This is a stronger schema test than core9 because the representative has private vertices in
two distinct singleton incidence types.  It is still not the strongest same-index-count2 test;
that should use a representative whose private vector has a coordinate equal to2.

The only unpolished part is explicit kernel computation of the singleton subtype populations;
two heavyweight `decide` attempts did not reduce and were removed from the smoke artifact.  The
population-equal input hypothesis is exactly the interface that the classification/positive
inversion layer is supposed to produce, so this does not affect the transport theorem itself.
