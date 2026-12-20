# The sharp nonlinear Maurey extension inequality

This Lean 4 project proves the inequality in Section 8, item 4, of [Naor, Peres, Schramm and Sheffield](https://arxiv.org/pdf/math/0410422v1#page=22) for real Banach spaces. The argument needs completeness only in the target. All norms are the given norms. The formalization covers the main extension theorem via the midpoint envelope. The paper's Markov type argument, the closed convex hull assertion and the computation of specific $L_p$ constants are outside this project.

## Theorems

For every fixed pair of nontrivial real normed spaces $X,Y$ with $Y$ complete and with both quadratic constants finite, every Lipschitz map $f:A\to Y$ on any subset $A\subseteq X$ has an extension $F:X\to Y$ satisfying

$$
\|F(x)-F(y)\|_Y\le S_2(X)K_2(Y)\operatorname{Lip}(f)\|x-y\|_X
\qquad(x,y\in X).
$$

The library entry point is [NPSS.lean](NPSS.lean). Import `NPSS` to access the following declarations.

| Declaration | Conclusion |
| --- | --- |
| [`NPSS.extend`](NPSS/Extend.lean) | Given any admissible $S,K>0$ and any nonnegative Lipschitz bound $L$ on the data, there exists an extension with bound $SKL$. |
| [`NPSS.optimal_loss`](NPSS/Main.lean) | The product $S_2(X)K_2(Y)$ is itself an admissible loss. |
| [`NPSS.extend_optimal`](NPSS/Main.lean) | One map on the entire source extends the data and satisfies the exact inequality with $\operatorname{Lip}(f)$ at every pair. |
| [`NPSS.extension_bound`](NPSS/Main.lean) | The extension modulus satisfies $e(X,Y)\le S_2(X)K_2(Y)$. |
| [`NPSS.sharp_real`](NPSS/Sharp.lean) | On the real line, both $e(\mathbb R,\mathbb R)$ and $S_2(\mathbb R)K_2(\mathbb R)$ equal one. |

[`Smooth` and `Convex2`](NPSS/Defs.lean) are the upper and lower quadratic inequalities in the question. Their constants enter as $S^2$ and $(K^{-1})^2$. Finiteness means that the corresponding set of positive admissible constants is nonempty. For nontrivial spaces, [`smooth_opt` and `convex_opt`](NPSS/Constants.lean) show that the two infima are positive and attained.

For a set $A\subseteq X$, the input is a function on the subtype `A`. The predicate `Data f L` uses the inherited distances. The definition [`Lip`](NPSS/Main.lean) takes the infimum of the nonnegative bounds, and [`data_opt`](NPSS/Constants.lean) verifies attainment for Lipschitz data. The predicate `Ext f B` quantifies over a single map $F:X\to Y$ with $F(a)=f(a)$ and $\|F(x)-F(y)\|\le B\|x-y\|$ for all $x,y$. The number `e X Y` is the real infimum of nonnegative losses that work simultaneously for all subsets, maps and admissible nonnegative bounds. The exact extension theorem proves admissibility directly at $S_2(X)K_2(Y)$. It does not rely on an assertion that the infimum defining the extension modulus is always attained. [Scaling](NPSS/Scaling.lean) handles empty subsets and zero bounds.

## Proof guide

1. [Dual norm tests](NPSS/Fenchel.lean) and [quadratic duality](NPSS/Dual.lean) give the upper quadratic inequality on the real continuous dual $Y^*$ with constant $K$. The test for a squared dual norm uses a scalar multiple of each unit vector. [Approximation](NPSS/Approx.lean) and the [closed isometric image](NPSS/Reflexive.lean) show that every element of $Y^{**}$ is evaluation at a point of $Y$.
2. [Upper and lower barriers](NPSS/Barrier.lean) on $X\times Y^*$ are ordered for all pairs of data points. The [pointwise supremum](NPSS/Envelope.lean) of the admissible family has a two-sided second-difference bound. A translated average of this supremum gives the upper bound.
3. [Dyadic slopes](NPSS/Slope.lean) converge, and at a prescribed point their limit is evaluation at the given value. [The midpoint identity](NPSS/Additive.lean) implies additivity of the limit in its dual variable.
4. The formal proof uses the same dyadic estimate as the paper and optimizes it differently. [Dyadic subdivision](NPSS/Mixed.lean) bounds differences of slopes by $(S^2\|x-y\|^2+K^2\|z\|^2)/2$ uniformly in the dyadic scale. After taking limits, additivity permits [rational rescaling](NPSS/Optimize.lean) of $z$. A scalar quadratic polynomial is then nonnegative on the rationals, hence on the reals. Its discriminant gives the [sharp mixed estimate for the limits](NPSS/Recover.lean). This argument does not require a product bound for arbitrary rectangles.
5. [Recovery in the target](NPSS/Extend.lean) uses one prescribed value to bound each additive functional, then applies real linearity, bidual representation and the dual norm formula. The proof works on the entire subset, with no finiteness or closedness assumption.

## Reproduction

The [toolchain](lean-toolchain) fixes Lean 4.33.1. The [Lake file](lakefile.toml) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The [manifest](lake-manifest.json) records the transitive dependencies.

With Elan, Git and GNU Coreutils installed, run these commands from this directory. A fresh installation needs network access to retrieve the toolchain and dependencies.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build NPSS
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the five main theorem signatures and the axiom dependencies of every public theorem in the project.

## Verification record

A clean source-by-source build compiled all 19 Lean files without warnings. A second build in a separate Linux project directory checked the 22 input files before and after running `lake build NPSS` and `lake env lean Audit.lean`. It also completed without warnings. The two runs produced identical signatures for the five principal results and identical axiom reports for all 31 public theorems. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

Both builds used the pinned precompiled dependencies. The second build checked their revisions against the manifest. A fresh network download of the dependency cache was not tested.
