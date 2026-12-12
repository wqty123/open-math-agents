# Toy scan bucket candidate audit: exact bucket key 757

Initial stream-representative audit found a promising candidate, but direct labeled enumeration invalidates it as a small toy bucket. This correction is important.

## Initial stream-representative observation

Independent parse of `/tmp/sicm0001.bin` found:

- bucket predicate: `bucketCode F = 757`, hence `LO=757`, `HI=758`
- unique type0 stream representative with this code: state `3662`
- parent rows: `[7,56,73,82,145,394]`
- level/cost/support: `6/15/9`
- exactly one positive scan outgoing edge in the real stream
- insertion candidate: mask `228`
- edge type: `1` (identity reference)
- child representative: state `23024`, rows `[7,56,73,82,145,228,394]`
- child level/cost/support/code: `7/20/9/985`

A scalar Lean kernel test of this exact parent/child stream node passes (`toyNodes_sat`, about 12s/4.7GB), and the semantic scanStep adapter is axiom-clean.

## Direct labeled census correction

Because every valid family in bucket 757 must use only vertices 0..9 (vertex 10 alone has weight 1024), direct exhaustive line-combination enumeration is easy. It gives:

- **14,952 labeled valid families** with exact bucket code 757
- line-count distribution: `2:79, 3:690, 4:3439, 5:6626, 6:2666, 7:1452`
- cost distribution: `6:127, 7:29, 8:729, 9:275, 10:3164, 11:1421, 12:1438, 13:3240, 14:1320, 15:1424, 16:281, 17:914, 18:574, 19:16`
- total positive scan outgoing insertions from these labeled parents: **3,965,441**
- nonzero-scan parents: 13,758; maximum outgoing count 877

Thus bucket 757 is **not** a small scan/mem-oracle toy bucket. The singleton type0 representative frequency only reflects orbit/reference compression. Because the bucket key is not permutation-invariant, many literal labeled families in the bucket are represented in the stream by canonical/type0 states outside the bucket.

## Architectural significance

This is now a concrete quantified demonstration of the bucket-sharding risk:

- representative-local scan frequency cannot estimate endpoint bucket workload;
- even an exact singleton representative bucket can expand to thousands of labeled families and millions of scan edges;
- production sharding must either validate enough representative evidence globally and transport it, duplicate scan evidence across bucket preimages, or redesign the shard assignment.

The positive result is that direct bucket enumeration itself is computationally cheap for low codes. A toy endpoint could potentially use a direct exhaustive census certificate, but bucket 757 is too large to be called minimal.
