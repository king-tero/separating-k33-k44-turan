# Separating the Turán numbers of $K_{3,3}$ and $K_{4,4}$

Bernardo Quintero · [ORCID](https://orcid.org/0009-0001-4667-150X)

[Paper](double.pdf) · [Source](double.tex) · [Formal proof](PROOF.md) · [Reproduction](validation/README.md) · [Claim map](validation/claims.json)

For arbitrarily large orders $n$, a graph with no $K_{4,4}$ can have over 3.4% more edges than any graph of that order with no $K_{3,3}$. More precisely, let $\gamma=(432/3125)^{1/3}$. Then

$$
\limsup_{n\to\infty}\frac{\operatorname{ex}(n,K_{4,4})}{n^{5/3}}\ge\gamma,
\qquad
\limsup_{n\to\infty}\frac{\operatorname{ex}(n,K_{4,4})}{\operatorname{ex}(n,K_{3,3})}\ge 2\gamma>1.034.
$$

The construction improves the classical lower bound at exponent $5/3$ along an infinite sequence. It leaves open whether the gain holds at every sufficiently large order and whether the exponent can be increased.

## The construction

Take a power of two $q\ge2$ and put $M=(q-1)(q^2+1)$. The core is a regular graph of degree $q^2$ on the nonzero vectors of an elliptic cone. A second system of neighbourhoods comes from a permutation of its vertices. The key is that two neighbourhoods from each system share at most three vertices. This allows the addition of $r$ new vertices, each with $q^2$ neighbours in the core, and a matching among the new vertices. For $0\le r\le M$ this gives

$$
\operatorname{ex}(M+r,K_{4,4})\ge (M/2+r)q^2+\lfloor r/2\rfloor.
$$

For $q\ge4$ the coefficient $\gamma$ already holds at $n=5(M+1)/4$. In the bipartite problem the same matrix construction gives at least $2Mq^2$ ones in an $M$ by $2M$ matrix without an all-one $4$ by $4$ submatrix.

## Verification

The Lean 4.34.1 project uses Mathlib's ordinary extremal number. [Bounds.lean](lean/Separation/Bounds.lean) contains the comparison `Separation.separation_1034`. Its only input is a lower limit on the desired order. The proof uses base-field coordinates. [PROOF.md](PROOF.md) explains the differences from the field-tower argument and the scope of the formal results.

Run `bash replay.sh` from the repository root to check the files, the 11 manuscript passages, the exported theorem inventory and two [finite computations](checks/README.md). This requires Bash, Python 3.10 or newer, zstd, diff and GNU coreutils. The optional `--tex` also tests exact PDF reproduction with the original TeX setup, pdfTeX 1.40.28 from TeX Live 2025. Other TeX installations can produce different bytes. To build a local reading copy, run `pdflatex double.tex` three times in a separate copy of the source directory.

For the full proof check, see the [kernel instructions and logs](validation/README.md). The automated workflow runs the file checks and finite computations on pushes to the main branch and on pull requests. A manual run can additionally rebuild the Lean sources and replay the project in a fresh kernel.

## Disclosure and licence

AI assisted with the construction, proofs, formalisation, finite checks and exposition. See the [citation file](CITATION.cff) and [Apache License 2.0](LICENSE).

