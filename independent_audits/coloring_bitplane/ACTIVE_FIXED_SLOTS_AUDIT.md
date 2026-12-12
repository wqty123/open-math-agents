# Active-order fixed-slot coloring glue — 2026-12-12

`ActiveFixedSlotsTest.lean` compiles rc0 in the combined isolated scan/rows/coloring overlay and is axiom-clean (`propext, Classical.choice, Quot.sound`).

Main theorem:

```lean
theorem activeFixedCompletionSlots_eq_completeBlocks (large : List Nat)
    (hne : large.all (fun x => x != 0) = true) :
    activeFixedCompletionSlots large = completeBlocks 13 large
```

where `activeFixedCompletionSlots` filters zero masks out of `fixedCompletionSlots`. This proves that the original active-order union packed certificate order is exactly the nonzero subsequence of the fixed 89-slot layout. It is semantic groundwork for compact color certificates; it does not solve bitplane transposition/expansion performance or production payload generation. The file also defines `fixedColorOfActivePacked`, the intended lane-wise target for a constructor: inactive fixed slots map to color zero, while an active slot maps to `colorAt packed r`, where `r` is the count of nonzero fixed slots before it.

Measured payload consequence on the 1000-row canonical sample: active nonzero slots average 55.845 of 89 (min 55, max 66), so active-order packed hex is about 55.8 chars/row rather than 89 chars/row. The fixed89 format wastes about 37 percent for color certificates.
