# Two finite checks

Run `bash replay.sh` from the parent directory with Python 3.10 or later. Both programs are deterministic, use the standard library and retain all rejection paths under optimization.

## Exponent coordinates

The program cyclic.py works at q = 2, 4, 8, 16. It generates the nonzero elements of the field of order q⁴ with a primitive polynomial, testing the full period. If z generates the subgroup of order M, put D = {i : Tr(z^i) = 1} and E = {i : Tr(z^((q+1)i)) = 1}. Indices are taken modulo M. The letter E here denotes an index set. The two families of column neighbourhoods are D − i and E − i. For the symmetric core the column of z^i is D − q²i. The program checks symmetry and the diagonal in this order and checks the trace identity (3) at every index. It computes the relative trace first and then uses the exponent table to take its norm.

In either family a common translation normalizes one of any three columns to index zero. The program checks all remaining pairs for a common triple of rows. For the mixed test it fixes two first-family columns at indices 0 and i. Exchanging them and translating once more changes the difference i to −i. Since M is odd, differences 1 through (M−1)/2 suffice. Within each fixed pair, the program records every four-element subset of the common rows that is covered by an additional column. A repeated subset is exactly a forbidden mixed square. The reported number of quartets sums records over these normalized pairs.

The edge counts use the first r additional columns, with r = (M+1)/4 + 1 for q ≥ 4 and r = 1 for q = 2. Both the count before the matching and the count including the matching are reported. As the proof of Proposition 6 shows, the last step requires only that the new edges form a matching.

## Coordinates in a quadratic extension

The second program independent.py runs at q = 2, 4, 8. It checks the diagonal and symmetry of the core directly and uses no translation symmetry. In the field of order q² choose θ of relative trace one and write X = (a+bθ,c+dθ). Use a scalar δ in the field of order q with absolute trace one. The program takes

    Q(X) = a² + ad + δd² + b(c+d).

The polar form is the trace of the determinant and Q is elliptic, since the binary form a² + ad + δd² is anisotropic. Thus these are coordinates for the same type of cone. The second family consists of the norms of all nonzero linear functionals on the plane over the field of order q², taken modulo norm-one scalar. There are (q⁴−1)/(q+1) = M classes. The proof of Theorem 2 identifies the M labels of the second test with distinct such classes.

The program checks every triple of columns within each family and the mixed four-column condition for every pair of core columns. It also checks the degrees. The two implementations make different choices of coordinates, labels and order. They test the construction without aiming to list identical matrices in the same order.

All finite checks are examples. None certifies an asymptotic assertion.
