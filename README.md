# The sharp universal constant in nonlinear Maurey extension

Siyuan Li · Revised December 20, 2026

The [first version omitted an earlier preprint](CORRECTION.md). Both extension bounds in the [revised paper](main.pdf) ([LaTeX source](main.tex)) follow directly from [Ma Yicen, Theorems 1 and 2](https://doi.org/10.5281/zenodo.24750963), [S. S. Ajiev, Theorem 9.4(a)](https://emj.enu.kz/index.php/main/article/download/569/371/908#page=23) and standard duality. The paper supplies two self-contained proofs and a Lean 4 formalization of the Banach space bound. We claim no priority for either bound.

For real Banach spaces with finite quadratic constants, every Lipschitz map from any subset of $X$ to $Y$ extends to $X$ with loss at most $S_2(X)K_2(Y)$. This is the bound conjectured by [Naor, Peres, Schramm and Sheffield, §8, item 4](https://arxiv.org/pdf/math/0410422v1#page=22), with the norms and constants from [equations (4) and (6)](https://arxiv.org/pdf/math/0410422v1#page=5). The universal coefficient is optimal on the real line.

Section 1.1 explains the implication from earlier work. Ma's Abel Markov type is bounded by fixed-time Markov type. His dual estimate bounds the target's linear Markov cotype by the Abel Markov type of its dual. With the [smoothness normalization in Ajiev, Definition 2.16](https://emj.enu.kz/index.php/main/article/download/561/365/902#page=26), the resulting bound is $e(M,Y)\le M_2(M)K_2(Y)$. Taking $M=X$ yields the Banach space inequality.

## Two proofs

Section 2 uses all the prescribed values at once. A scalar function on $X\times Y^*$ lies between two families of quadratic barriers. The two diagonals of a rectangle control the change in its vertical slopes. Passing to dyadic limits gives an element of $Y^{**}$ at each point, and reflexivity gives the extension into $Y$.

Section 3 gives a fixed-time proof of the metric bound for any metric space $M$ of Markov type two. For $K_2(Y)<\infty$ the loss is at most $M_2(M)K_2(Y)$, and for nonempty data the range lies in the closed convex hull of the original values. Harmonic interpolation on a finite weighted graph gives a bound on energy. Convex separation then gives all pairwise inequalities at once. The section also proves $M_2(X)\le S_2(X)$ by centering the interior steps of a reversible walk.

Section 4 checks that the bound for $L_p$ to $L_q$ is $\sqrt{(p-1)/(q-1)}$ for $2\le p<\infty$ and $1<q\le2$.

## Formal scope

The [Lean 4 project](lean/README.md) follows Section 2. It fixes Lean 4.33.1 and a [specific Mathlib revision](lean/lakefile.toml). The [definitions](lean/NPSS/Defs.lean) spell out the norm inequalities and the extension property. The principal statements in [NPSS/Main.lean](lean/NPSS/Main.lean) are

- **NPSS.optimal_loss** establishes that the product of the two optimal constants is itself an admissible loss.
- **NPSS.extend_optimal** supplies one extension on all of $X$ with the exact bound at every pair.
- **NPSS.extension_bound** states the inequality for the extension modulus.

These statements quantify over nontrivial real normed spaces, with completeness required of the target. This includes the Banach spaces of Theorem 1. The [real-line calculation](lean/NPSS/Sharp.lean) checks optimality of the universal coefficient. The general metric theorem, convex hull assertion and the calculations in Section 4 are proved on paper only.

## Reproduction

Check the distribution before recompiling. A fresh PDF can differ in metadata. Use pdfLaTeX with `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools` and `hyperref`. The paper also uses `microtype` when installed.

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

With elan and network access for the pinned dependencies and caches, run

~~~sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build NPSS
lake env lean Audit.lean
~~~

[Audit.lean](lean/Audit.lean) prints the statements and axiom dependencies. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proofs, drafted the manuscript, wrote the Lean code and performed internal AI reviews. No independent human peer review is claimed.
