# Disconnected/join low-clique closure notes

Let H=complement(G) be disconnected. The connected components of H induce a join
decomposition of G. Chromatic numbers add over a join. Exact criticality of the join implies
exact criticality of each nonsingleton factor, because deleting a vertex in one factor must
lower the total chromatic number while the other factors remain unchanged.

Write s for the number of singleton H-components. A nonsingleton component cannot have
chromatic factor 1: deletion would not reduce that factor's contribution. It also cannot have
factor 2: the only 2-critical graph is K2, whose complement is disconnected and therefore
cannot be a connected H-component. Hence every nonsingleton factor has critical chromatic
number at least 3.

If the nonsingleton component orders/values are (n_i,r_i), then

  sum n_i + s = 11
  sum r_i + s = 6
  sum (n_i-r_i) = 5.

Since each r_i>=3, there are at most two nonsingleton factors.

## Two nonsingleton factors

The only chromatic split is 3+3. A 3-critical graph is an odd cycle, so both n_i are odd;
their sum is even and cannot equal 11. Thus the two-factor case is impossible. (Also order-3
complements are disconnected, but parity already suffices.)

## One nonsingleton factor

The possibilities are:

- r=3, n=8, s=3; impossible because a 3-critical graph is an odd cycle and cannot have order 8.
- r=4, n=9, s=2;
- r=5, n=10, s=1.

Computational component catalogs use direct clique-cover criticality tests:

- connected order9 candidates for exact4-critical complements: 75,700
- exact4-critical complement types: 124
- after adding two isolated vertices, support-valid geometric exact covers: 0

Thus the r=4,n=9,s=2 case has no terminal geometric realization.

For r=5,n=10,s=1:

- connected order10 candidates: 1,156,842
- exact5-critical complement types: 2,707
- after adding one isolated vertex, positive geometric types: 6 / valid covers 7
- these exactly match all six disconnected support-valid d11 catalog rows, with no extras.

Together with the connected branch, this gives a full computational dichotomy for order-11
low-clique complements, modulo certification of the finite graph generation/enumeration.
