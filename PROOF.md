# A coordinate proof of the separation

Bernardo Quintero

The article and the Lean project prove the same matrix theorem and the same separation of ordinary Turán numbers. They use different descriptions of the two neighbourhood systems. This note explains how to read the formal argument. All declaration names below are in the namespace `Separation`.

## What is counted

`E3 n` and `E4 n` are Mathlib's `SimpleGraph.extremalNumber` for the complete bipartite graphs with two parts of size three and four. Edges are unordered and containment is ordinary subgraph containment. Extra edges within the parts of a forbidden copy cannot invalidate it.

For a relation $R$, `Free j R` rules out injections of $j$ row indices and $j$ column indices with all $j^2$ incidences present. The two injections need not have disjoint images. In the adjacency matrix of a loopless graph a common label would force a diagonal one. The matrix extremal number `Z j a b` is the supremum of the numbers of ones in such free matrices on `Fin a` and `Fin b`. The set of counts is bounded by $ab$.

Put $q=2^m$, $m\ge1$, and $M=(q-1)(q^2+1)$. The theorem `two_systems` in [Matrix.lean](lean/Separation/Matrix.lean) gives a symmetric, loopless, $q^2$-regular matrix $C$ on $M$ labels and a permutation $\pi$. The first matrix excludes a $3$ by $3$ all-one submatrix. Concatenating it with the matrix whose entries are $C(\pi x,y)$ excludes a $4$ by $4$ all-one submatrix. The column sets are disjoint tagged copies, so a label from one system may also occur in the other.

## The construction over the base field

Work over a finite field $k$ of characteristic two. Choose $\delta$ outside the image of $x\mapsto x^2+x$, possible since zero and one have the same image. Then
$$
  n(a,b)=a^2+ab+\delta b^2
$$
vanishes only at the origin. This property is called `Good δ`. The choice is proved in `exists_good` and instantiated over `GaloisField 2 m`. No condition on the existence of a suitable form occurs in `two_systems`.

Write $X=(a,b,c,d)$ and let
$$
  Q(X)=n(a,d)+b(c+d).
$$
The labels are the nonzero zeros of $Q$. Write $B$ for its polar form. For $Y=(a',b',c',d')$ put
$$
 H(X,Y)=ac'+ca'+\delta(bd'+db'),\qquad
 N(X,Y)=n(H(X,Y),B(X,Y)).
$$
The two tests are $B=1$ and $N=1$. To interpret the formulas, take $\theta^2=\theta+\delta$ and regard $X$ as the pair $(a+b\theta,c+d\theta)$. The determinant of the two pairs is $H+B\theta$. The code uses only the four coordinates and the identities in [Base.lean](lean/Separation/Base.lean) and [Pencil.lean](lean/Separation/Pencil.lean).

Why should the second test have the same degrees and triple intersections as the first? Put $u=ac+ad+\delta bd$, $v=bc+ad$. The quadratic map
$$
       \Phi(X)=(u,n(a,b),n(c,d)+v,v)
$$
satisfies $Q(\Phi(X))=0$ and $B(\Phi(X),\Phi(Y))=N(X,Y)$. On the cone equality of images forces proportionality and then equality, since squaring is injective. Finiteness makes the map a permutation. See `normMap_Q`, `normMap_B`, `phi_injective` and `norm_equiv` in [Norm.lean](lean/Separation/Norm.lean). Relabelling the second set of columns leaves just a permutation of the rows.

## Why four common rows are impossible

Three columns in one system are handled by `trace_free` and the permutation. In the remaining case fix the two trace labels $A,A'$, put $D=A+A'$ and assume four distinct rows satisfy both trace tests. The proof of `two_columns` constructs a frame. With $J$ denoting multiplication by $\theta$ in coordinates, it supplies $T=u_0D+JD$, a vector $R$, and $B(T,A)\ne0$. The null directions of $D^\perp$ have representatives
$$
  X(t)=t^2T+tD+R,\qquad X(\infty)=T.
$$
The four rows give four distinct parameters because the condition $B(X,A)=1$ fixes their scale. The parameter type is `Option k`, with `none` representing infinity.

For a norm label $Z$, the polynomial
$$
       N(X(t),Z)+B(X(t),A)^2
$$
has cubic coefficient $b=N(D,Z)$ and leading coefficient $n(u_0,1)b+B(T,A)^2$. This affine relation with nonzero constant term fixes the scaling of the quartic. In particular two such forms with four common projective roots have identical coefficients. [Quartic.lean](lean/Separation/Quartic.lean) handles a root at infinity explicitly. It uses formal polynomials even when $k$ is small.

The coefficient comparison in `Frame.norm_rigidity` then gives equality of the two norm forms on all of $D^\perp$. To use that equality, choose scalars $r,s$, not both zero, with $Y=rZ+sJZ\in D^\perp$. Since $N(Y,W)=n(r,s)N(Z,W)$ and $N(Z,Z)=0$, the second label $Z'$ satisfies $N(Z,Z')=0$. Anisotropy gives $B(Z,Z')=0$, so the null labels are proportional. A common row of the norm columns fixes the square of the proportionality factor, hence the factor itself. This contradicts distinctness. See `rotate_into`, `N_jmul` and [Incidence.lean](lean/Separation/Incidence.lean).

## From the matrix to the separation

The proof of `finite_bound` uses a matching among the extra vertices. It establishes
$$
 (M+2r)q^2+2\lfloor r/2\rfloor\le 2\operatorname{ex}(M+r,K_{4,4})
 \qquad(0\le r\le M).
$$
The factor two comes from the degree sum. The order $5(M+1)/4$ for $q\ge4$ then gives the coefficient $\gamma=(432/3125)^{1/3}$ without a rounding loss. The following are the main entry points.

| Declaration | Formal conclusion |
| --- | --- |
| `separation_subsequence` | A sequence of orders $n$ tends to infinity with $E_4(n)\ge\gamma n^{5/3}$ at every term. |
| `upper_bound` | $2E_3(n)\le n^{5/3}+2n^{4/3}+n$ for every $n$. |
| `separation_ratio` | For each $0\le c<2\gamma$ and each $L$, some $n\ge L$ satisfies $cE_3(n)<E_4(n)$. |
| `separation_1034` | The same strict inequality with the exact rational $c=517/500$. |
| `interval_gain` | $E_4(n)>0.51 n^{5/3}$ for $q=2^m$, $m\ge1$, and $9M\le8n\le11M$. |
| `rectangular_subsequence` | A sequence of orders tends to infinity with $z_4(n,n)\ge 2\gamma n^{5/3}$. |
| `Z4_rect` | $z_4(a,2M)\ge 2aq^2$ for $0\le a\le M$. |
| `Z3_upper` | $z_3(a,b)\le ab^{2/3}+2b^{4/3}+a$. |
| `rectangular_comparison_powers` | For each $c<2^{1/3}$, the inequality $c z_3(M,2M)<z_4(M,2M)$ holds for all sufficiently large $m$. |

The comparison bound is proved in the project. Its elementary input is that for each fixed row $i$ a triple of its neighbours can belong to at most one other row. If $d_i$ is its degree and $d_{ij}$ denotes the number of common neighbours, then
$$
   \sum_{j\ne i}\max(d_{ij}-2,0)^3\le d_i^3.
$$
[Triples.lean](lean/Separation/Triples.lean) proves the count using ordered triples. [Furedi.lean](lean/Separation/Furedi.lean) and [Upper.lean](lean/Separation/Upper.lean) use the resulting moment estimates. The paper cites Füredi and Nikiforov for the classical leading coefficient. Its displayed rectangular estimate has slightly larger error terms.

## Scope

The formal inequalities use thresholds and unbounded sequences. They give the stated bounds on the limit superior and limit inferior by the usual definitions. Both denominators in the comparisons are eventually positive, as witnessed by a single edge or a single one. The statements make no boundedness assumption about the sequence of ratios. The formal constant is the real cube root of $432/3125$. Its six-digit decimal expansion and the alternative expression obtained by optimization in the paper are not separate formal claims.

The paper gives a field tower, an explicit power map, a basis of five quartics and an asymptotic optimization for the displayed construction. The formal project provides an independent coordinate proof of the terminal bounds. It does not identify the two coordinate systems by a formal isomorphism, prove that the map above is the specified power map in such coordinates, or verify the paper's derivative calculation, the historical lower bound of Brown, or the Kővári–Sós–Turán upper bound. No conclusion about an exponent larger than $5/3$ follows from this separation.

Both ordinary ratio proofs use the finite construction and the upper bound through a cofinal comparison. The numerical proof uses `separation_coefficient_gap` for the strict inequality $1.034<2\gamma$. The dependency lists show the relevant earlier entries in the map and omit auxiliary lemmas.

The [statement inventory](validation/report/statements.txt) includes definitions and types. The [claim map](validation/claims.json) links the principal conclusions to passages in the source. [Reproduction instructions](validation/README.md) distinguish kernel replay from the finite checks.

