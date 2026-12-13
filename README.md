# Heights from finite images

How large an image can two finite modules have in common? How much height can an integer zero sum carry on a small set of primes? This Lean development treats both questions and several linear and combinatorial steps from Sigurd Høystad’s *Heights from finite images*.

The [nine statements](FiniteImagesChallenge.lean) can be read independently. [FiniteImagesSolution](FiniteImagesSolution.lean) imports the proofs. All results are unconditional with the hypotheses displayed in their statements.

## The finite image

For a discrete valuation ring with uniformizer $π$ and finite residue field $k$, let $c_i$ and $t_i$ be descending cyclic lengths. Append zeros to use the same index set. A zero length gives the trivial quotient. The sharp formula is

$$
\max_{f:C\to P} |\operatorname{im}f|
= |k|^{\sum_i \min(c_i,t_i)}.
$$

In [Local](FiniteImages/Local.lean), `dvr_maximum_image` uses `IsGreatest` so that membership supplies an attaining map and the upper-bound clause covers every map. The presentations are linear equivalences, with finite products representing finite direct sums.

For the upper bound, write $I_h=π^h f(C)$. Multiplication by $π$ takes $I_h$ onto $I_{h+1}$. Its kernel embeds into the corresponding torsion subgroup of $π^h P$. On the source side the kernels of $f$ restricted to $π^h C$ decrease with $h$. Thus $|I_h|/|I_{h+1}|$ is bounded by each of the corresponding layer ratios. [Layers](FiniteImages/Layers.lean) proves these counts by cross multiplication. At each depth the indices of lengths greater than $h$ form nested initial segments, so their intersection has the smaller size. A descending induction from the depth killing the source gives the exponent above. On each cyclic pair multiplication by $π^{t_i-\min(c_i,t_i)}$ into the target quotient realizes precisely the required size.

[Integer](FiniteImages/Integer.lean) treats cyclic moduli $\prod_p p^{c_{p,i}}$ and $\prod_p p^{t_{p,i}}$ for a finite family of distinct primes. The Chinese remainder theorem separates the primes. Bézout’s identity kills all off-diagonal maps between different primary blocks. The resulting maximum is the product of the primewise maxima.

## The arithmetic endpoint

Let $a$ be a primitive zero-sum tuple of $n$ nonzero integers with no nonempty proper zero subsum. Write $H=\log\max_i |a_i|$ and $P=\log\operatorname{rad}(\prod_i |a_i|)$. For **every** $n\ge3$, the difference $H-(2n-5)P$ is unbounded above. In particular, for any $η>0$ there are tuples at arbitrarily large height with $H>(2n-5-η)P$.

[Lucas](FiniteImages/Lucas.lean) advances the odd and even members of $D_0=2$, $D_1=1$, $D_{j+2}=D_{j+1}+uD_j$ together. For $s=2n-5$ and $u=t(t-1)$ this gives positive integers $b_i$, with $b_0=1$, satisfying

$$
t^s=(t-1)^s+\sum_{i=0}^{n-3} b_i u^i.
$$

Keep the positive left side and negate each term on the right. The entry $-1$ gives primitivity. A nonempty proper subset or its complement consists entirely of negative terms. For $t=2^{2\cdot3^j}$, repeated cubing gives $t-1=3^{j+1}w$ with $w>0$. Every prime in the tuple divides $2(\prod_i b_i)3w$. Hence

$$
H\ge s\log t,\qquad P+j\log 3\le \log(2\prod_i b_i)+\log t.
$$

[Lower](FiniteImages/Lower.lean) chooses $j$ to beat the specified real threshold. At $n=3$ the tuple is simply $(t,-(t-1),-1)$. This argument concerns the lower direction of the $n$-conjecture.

## Linear and curve arguments

* [Multiplication](FiniteImages/Multiplication.lean) works over any field. A separating functional gives a nonconstant vector in the annihilator. Interpolating on its finite set of values isolates a nonempty proper fiber on which every member of the subspace sums to zero.
* [Exchange](FiniteImages/Exchange.lean) uses coordinates dual to a row basis on $W=ℚ^s$. A nonzero coefficient permits a basis exchange. Any block labels constant on such exchanges therefore give a unique sum of vectors supported on their own blocks, in particular for exchange components. Independent nonzero block scalings preserve the normalized image $J(x)W$. The separate grid theorem moves one coordinate at a time. Each normal missing the current point forbids at most one new coordinate value. For the manuscript application one takes only normals missing the original point and a grid of size greater than their number.
* [Slots](FiniteImages/Slots.lean) assumes the numerical order bounds coming from subset Wronskians. At most three columns leave two rows without first place. If $d>5χ$, each of these rows needs two second places. The columns cannot supply four. Two zeros per column also preclude distinct rows of positive common degree when $q\le2$.
* [Six](FiniteImages/Six.lean) gives an independent degree-six exclusion in characteristic zero. After $t=-X$ and absorption of signs, the columns are $X^i(X+1)^j$ with $i+j\le6$. Write the distinct support in lexicographic order, separating $i=0$ from $i>0$. At least two orders vanish at each marked point and some order at zero is positive. Lean checks a finite table of integer coefficient functionals by kernel reduction. One functional isolates exactly one column on every eligible support. A relation with every coefficient nonzero is therefore impossible, excluding a rank-four circuit.

The formalization stops at the explicit order hypotheses and the algebraic block and grid lemmas. The derivation of Wronskian estimates, the height and local norm estimates for the full equivalence of (I) and (H), and conditional arithmetic upper bounds lie outside these statements.

## Verification

Use the pinned Lean 4.35.0 toolchain and the Mathlib revision in the manifest. With dependencies available, run

```sh
lake --wfail build
lake build FiniteImagesChallenge
lake --wfail build FiniteImagesCompare
```

The default build includes [the recursive axiom audit](FiniteImagesAudit.lean). Only the isolated Comparator challenge contains deliberate theorem placeholders, which give warnings in the second command. [The comparison](FiniteImagesCompare.lean) reads its compiled declarations as data and checks types and definition bodies in the solution environment. The solution never imports the challenge. The configuration for Lake Comparator is [comparator.json](comparator.json).

## Provenance

The working manuscript supplies the finite image argument on pages 2 and 8, the exchange and grid arguments on pages 3–5, the duality and arithmetic examples on pages 12–13, and the three-point configuration on pages 15–16. The project’s five-section notes and Lucas recurrence argument extend these examples. The multiplication proof and degree-six certificate incorporate the project’s earlier Lean prototypes.

The lower slope appears in J. Browkin and J. Brzeziński, [*Some remarks on the abc-conjecture*](https://www.jstor.org/stable/2153551), Mathematics of Computation 62 (1994), 931–939, Theorem 1. For the function-field setting see Nils Bruin, [*Generalization of the ABC-conjecture*](https://www.cecm.sfu.ca/~nbruin/scriptie.pdf), Leiden, 1995, Chapters 6–8. No claim of priority is intended. See [formalization.yaml](formalization.yaml) for author, tooling and source details.
