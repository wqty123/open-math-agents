# Direct exact-five MILP certificates

`direct_exactfive_milp.py` is a positive-certificate generator for a full exact-five proper completion coloring. It assigns one color to every large block and complement pair, restricts large blocks to colors 0–4, and enforces at most one incident line of each color at every vertex. Because the input hypergraph is pairwise linear, these vertex/color incidence constraints exactly encode properness of the line coloring. A feasible MILP point is therefore a sound certificate; a solver failure is not a mathematical negative result.

`direct_exactfive_d7s12_failures.jsonl` contains independently verifier-checked direct exact-five certificates for the two depth7/support12 rows where the StrongLow-derived conversion route failed. Verification command:

```
python3 verify_exactfive_keyed_parallel.py direct_exactfive_d7s12_failures.jsonl 4
```

Result: `2/2 ok`.
