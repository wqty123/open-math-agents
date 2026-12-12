# Toy scan bucket candidate: exact bucket key 757

Independent parse of `/tmp/sicm0001.bin` found unusually small exact parent-bucket candidates. The best current scan/mem-oracle toy candidate is:

- bucket predicate: `bucketCode F = 757`, hence `LO=757`, `HI=758`
- unique type0 stream representative with this code: state `3662`
- parent rows (decimal masks): `[7,56,73,82,145,394]`
- level/cost/support: `6/15/9`
- exactly one positive scan outgoing edge in the real stream
- insertion candidate: mask `228`
- edge type: `1` (identity reference, no stored permutation)
- child representative: state `23024`, rows `[7,56,73,82,145,228,394]`
- child level/cost/support/code: `7/20/9/985`

Why this is promising:

1. The endpoint scan closure is nonempty but minimal: one real scan insertion.
2. The child cannot enter bucket 757 under any vertex permutation. Its vertex-multiplicity multiset is `[3,3,3,3,3,3,2,2,1]`; by rearrangement its minimum possible orbit bucket code is `3(1+2+4+8+16+32)+2(64+128)+256=829>757`.
3. The root has invariant bucket code 0, so it is outside the bucket.
4. Therefore bucket-local scan evidence is needed only for orbit variants of state3662 that land in code757. Representative scan evidence can be transported over those variants mathematically.
5. Since state3662 has support9, the dense support12 coloring conjunct is vacuous for its orbit. The toy isolates scan/catalog/mem-oracle rather than coloring.

Caveat: exact-code frequency was measured over the stream's type0 representative states, not over all labeled vertex-permutation variants. That is the correct compression layer if every valid labeled family is represented up to the stream's explicit permutation references, but the coverage proof still must use the mem-oracle/catalog certificate rather than this scalar audit directly.
