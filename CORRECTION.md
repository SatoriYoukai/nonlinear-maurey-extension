# Correction to The sharp universal constant in nonlinear Maurey extension

Siyuan Li · December 20, 2026

The first version overlooked [Ma Yicen's December 2, 2026 preprint](https://doi.org/10.5281/zenodo.24750963). We withdraw any suggestion of priority for either the Banach space bound $e(X,Y)\le S_2(X)K_2(Y)$ or the metric bound $e(M,Y)\le M_2(M)K_2(Y)$.

Both follow directly from Ma's Theorems 1 and 2, [S. S. Ajiev's Theorem 9.4(a)](https://emj.enu.kz/index.php/main/article/download/569/371/908#page=23) and standard duality. Ma's finite extensions already take values in the convex hull of the data. For reflexive targets the global closed convex hull conclusion follows by imposing this weakly closed constraint in the compactness argument.

[Section 1.1 of the revised paper](main.pdf) explains the implication. The two proofs and [Lean 4 project](lean/README.md) are unchanged. The formalization verifies the Banach space bound via the envelope construction and checks sharpness on the real line. The metric argument and the specific Lebesgue space estimates are paper proofs.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proofs, drafted the paper and this correction, wrote the Lean code and performed internal AI reviews. No independent human peer review is claimed.
