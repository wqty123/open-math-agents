# Connected triangle-free order-11 graph-generation states

`tf_generation_states.bin.xz` is an xz-compressed binary census of canonical connected
triangle-free order-11 graph states with maximum degree at most 5, organized by edge count
`e=0..27`.  Each record is one canonical adjacency bitmask in 7 little-endian bytes.  The bit
for unordered pair `(i,j)`, `i<j`, is at index `j(j-1)/2+i`.

Generation semantics:

- start from the empty canonical state;
- at each layer, try every missing edge;
- reject degree greater than 5 or any triangle;
- reject states that cannot reach minimum degree 2 by the final layer;
- require the support (non-isolated vertices) to remain connected;
- canonicalize the child and deduplicate.

Completeness of the support-connected restriction is elementary: every connected final graph
can be built by first adding the edges of a spanning tree in expansion order from a root and
then adding all remaining edges.  Every prefix is connected on its support.  Minimum degree 2
is a proved consequence of factor-criticality in the triangle-free exact-critical branch, and
maximum degree 5 follows from minimum degree at least 5 in a 6-critical complement.

Current scale:

- canonical states across layers: 90,019
- final full-support minimum-degree-2 states: 17,828
- raw binary size: 630,133 bytes
- xz size: 318,844 bytes

The remaining trust/kernelization issue is canonicalization: the compressed census is small
enough for the 512KiB certificate budget, but a kernel checker still needs a verified canonical
form computation or an explicit isomorphism-search certificate format.  This artifact is therefore
a strong compression/census artifact, not yet a finished Lean kernel certificate.
