# The sharp universal constant in nonlinear Maurey extension

Siyuan Li

The [paper](main.pdf) ([single-file LaTeX source](main.tex)) proves that every Lipschitz map from any subset of a real Banach space $X$ into a real Banach space $Y$ extends to all of $X$ with loss at most $S_2(X)K_2(Y)$, whenever both constants are finite. The norms are the original norms. The coefficient one is optimal already for the identity on the real line.

This proves the conjecture of [Naor, Peres, Schramm and Sheffield, §8, item 4](https://arxiv.org/pdf/math/0410422v1#page=22), with the normalizations in [equations (4) and (6)](https://arxiv.org/pdf/math/0410422v1#page=5). In particular, for $2\le p<\infty$ and $1<q\le2$ the loss from $L_p$ to $L_q$ is at most $\sqrt{(p-1)/(q-1)}$.

## Two proofs

Section 2 uses all the prescribed values at once. A scalar function on $X\times Y^*$ lies between two families of quadratic barriers. The two diagonals of a rectangle control the change in its vertical slopes. Passing to dyadic limits gives an element of $Y^{**}$ at each point, and reflexivity gives the extension into $Y$.

Section 3 proves a stronger assertion for any metric space $M$ of Markov type two. For $K_2(Y)<\infty$ the loss is at most $M_2(M)K_2(Y)$, and for nonempty data the range lies in the closed convex hull of the original values. Harmonic interpolation on a finite weighted graph gives a bound on energy. Convex separation then gives all pairwise inequalities at once. The section also proves $M_2(X)\le S_2(X)$ by centering the interior steps of a reversible walk.

Section 4 gives the norm estimates needed for the Lebesgue space bound.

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
