# Independent audit of R1 canonical witness generator (2026-12-11)

Source: `canonical_witness_r1_20261211.py`.

## Verifier semantics

The verifier is semantically aligned with `LowMatchingCertificate` + residual-degree endpoint:

- selected edges are required to be pair-adjacent (no common large block);
- endpoint forbidden colors are exactly the colors of large blocks containing an endpoint, so avoiding them implements the block-compatibility clause;
- duplicate edge colors at a vertex are rejected, implementing the low-edge disjointness clause;
- degree demands are exactly 3 at each rep1/A vertex, 1 at each rep2/B vertex, and at most 1 at low vertices.

Because the ambient hypergraph is linear and pair-covering, non-large-block adjacency implies the two vertices form an actual pair block. Thus pair-adjacency is the correct finite witness condition.

## Independent replication

I reimplemented the missing local setup and ran the unchanged witness/verifier logic on this session's independent biglines data:

- q3 triangle/adj2 first300 depth11 h>=7 rows: 300/300 witnesses generated and verifier accepted;
- q4 C4 first200 depth11 h>=7 rows: 200/200 witnesses generated and verifier accepted.

This independently reproduces R1's small-sample claims. R1's q4 full log reports 2116/2116 exact-color canonical allocations.

## Caveats

- This is a constructive finite certificate route, not yet a uniform mathematical proof.
- The generator uses randomized/large-coloring search. Verifier soundness is good, but completeness still needs either proof or compact machine-checkable coverage data.
- The h7/q4 low filler may have width1. Width2-only filler is false in 32/2082 independent h7/q4 rows.
- q3 adj0 (seven rows) and q5 ten rows are outside this generator so far.
- The witness format does not yet include a kernel-oriented canonical serialization, but the verifier logic is simple enough to port to Lean as a finite checker.

## q5 ten-row completion (this session)

I independently extracted the ten depth11 h>=7/q5 rows. All are h7 with exactly two rep2/B vertices. I implemented a canonical `AA C5 + one leaf at each A` generator and verifier: the two B vertices are leaves, and the other three leaf slots are distinct low vertices. All ten rows generate witnesses verified by the same exact degree/color semantics. Notably, all ten use the deterministic lexicographic large coloring (`colorindex=0`), so no random recoloring is needed. Compact witness data is in `q5_c5_witnesses.json`; generator script is `scan_q5_c5_witnesses.py`.

This closes the q5 branch as a finite constructive certificate family, assuming the census/proof that these are the only q5 rows and that the A-induced graph is complete enough to contain the recorded C5. It remains a finite certificate route rather than a uniform q5 theorem.

## q3 full/exception closure audit

R1's full scan reports 48062 canonical witnesses plus three adj2 canonical failures and seven skipped adj0 rows. The ten exception/general witnesses in `q3_exception_witnesses.json` were independently rechecked here with `verify_general_witnesses.py`: all 10 pass exact large-coloring, pair-adjacency, forbidden-color, degree, and same-color-intersection checks. Thus the depth11 h7/h8 q3 branch is computationally closed as finite constructive certificates: 48062 canonical + 10 general exceptions.

Correction: the unique geometric badB row is
`11 1fff 7 25 98 161 266 1552 6656 146 321 304 84`.
The row previously quoted in this session (`[7,25,42,84,194,97,140,328,3584,4616,385]`) was an extraction/transcription error and is not in `biglines_K5_d11.txt`.

## q1/q2 strict versus flexible mixed canonical

R1's strict BB-canonical full scan reports 400995/402175 fixed-lex witnesses. Independent audit confirms the verifier logic is endpoint-correct, but the strict shape is not universal: parity sometimes forces a low filler even when every low vertex adjacent to the required hub is a dead rep5 vertex or otherwise incompatible. Example q1/h9 row `[7,25,42,84,194,176,770,1296,2066,6400,3584]`: the two rep3 lows are not adjacent to A, while the A-adjacent lows are rep5 and hence width0.

A flexible mixed canonical — arbitrary number of B leaves, with remaining B covered by a mixed matching allowing BB and compatible BL edges — solves all first20 strict failures from R1's full log under fixed lex coloring (20/20 verified), and all 210 first30-per-type local q1/q2 samples. This is a broader but still highly structured witness family. See `q12_flexible_mixed.py` and `q12_first20_strictfail_flexible.log`.
