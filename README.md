# Complete Structure of Almost Perfect Additive Complements and Resolution of the van Doorn–Liu–Tang Conjecture

This repository places into the public domain (**CC0 1.0 Universal**) a complete elementary proof of the exact structural classification of all infinite almost perfect additive complements, resolving the spectral gap conjecture of Wouter van Doorn, Boning Liu, and Quanyu Tang (`arXiv:2610.35027`, October 2026), together with Lean 4 formalizations of the core algebraic/spectral modules and a Python computational verification suite.

> **Transparency & AI-Assistance Note:** This proof, its computational checks, and its Lean 4 formalization were developed with AI assistance and reviewed via two independent adversarial proof audits. The three core mathematical modules (20 key theorems, 2,089 lines of Lean 4) have been mechanically checked by the Lean 4.37 kernel with zero `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The outer combinatorial lemmas (Lemmas 1–5 and end-to-end assembly in Theorem 1) are presented in full self-contained detail in the paper and tested in Python; independent human scrutiny and completion of full end-to-end Lean 4 formalization are warmly welcomed.

---

## Main Results

Let $`A, B \subseteq \mathbb{Z}_{\ge 0}`$ be infinite sets with counting functions $`A(x) := |A \cap [0, x]|`$ and $`B(x) := |B \cap [0, x]|`$. Recall that $`A, B`$ are **almost perfect additive complements** if $`A + B`$ contains all sufficiently large integers and $`A(x)B(x) - x \not\to \infty`$ as $`x \to \infty`$.

### Theorem 1 (Complete Structure Theorem)

Infinite sets $`A, B \subseteq \mathbb{Z}_{\ge 0}`$ are almost perfect additive complements **if and only if** there exist shifts $`a_0, b_0 \in \mathbb{Z}_{\ge 0}`$, a positive integer $`M \ge 1`$, finite sets $`A_0, B_0 \subseteq \lbrace 0, 1, \dots, M - 1 \rbrace`$ with $`0 \in A_0 \cap B_0`$ and $`A_0 \oplus B_0 \equiv \mathbb{Z}/M\mathbb{Z} \pmod M`$, and infinite *perfect* additive complements $`A', B' \subseteq \mathbb{Z}_{\ge 0}`$ ($`A' \oplus B' = \mathbb{Z}_{\ge 0}`$) such that

$$
A = a_0 + A_0 + M A', \qquad B = b_0 + B_0 + M B'.
$$

### Corollary 1 (Global Uniqueness)

For any infinite almost perfect additive complements $`A, B \subseteq \mathbb{Z}_{\ge 0}`$ decomposed as in Theorem 1, $`r_{A, B}(n) \in \lbrace 0, 1 \rbrace`$ for **all** $`n \in \mathbb{Z}_{\ge 0}`$, and $`r_{A, B}(n) = 1`$ for all $`n \ge a_0 + b_0 + M`$.

### Corollary 2 (Exact Identity of Spectra)

As $`x \to \infty`$,

$$
\frac{A(x)B(x)}{x} = \frac{A'(x/M)B'(x/M)}{x/M} + o(1),
$$

so the Lagrange-like spectrum of infinite almost perfect additive complements coincides identically with the Bárány–Fang–Sándor spectrum $`\mathcal{L}`$ of infinite perfect additive complements.

### Corollary 3 (Resolution of the van Doorn–Liu–Tang Conjecture & Elementary Proof of Chen's Conjecture)

For every pair of infinite almost perfect additive complements $`A, B \subseteq \mathbb{Z}_{\ge 0}`$,

$$
\limsup_{x \to \infty} \frac{A(x)B(x)}{x} \in \left\lbrace \frac{3}{2} \right\rbrace \cup \left[\frac{8}{5}, 2\right],
$$

excluding the open interval $`\left(\frac{3}{2}, \frac{8}{5}\right)`$ without weak limits, measure theory, or the Gabardo–Lai convolution factorization theorem.

---

## Repository Contents

- `structure_of_almost_perfect_additive_complements.pdf` — Compiled PDF of the complete self-contained proof.
- `structure_of_almost_perfect_additive_complements.tex` — LaTeX source (`amsart`).
- `verify_proof.py` — Standalone Python 3 verification suite stress-testing Lemmas 1–6, Parseval refutation, de Bruijn extraction, the exact $`\varepsilon_k`$-recurrence, and empirical impossibility of $`r(n_0) \ge 2`$.
- `lean_proof/` — Lean 4.37 + Mathlib project formally verifying the three core mathematical modules (20 theorems, **0 `sorry`**, verified with `#print axioms`):
  - `LeanProof/AlgebraicRigidity.lean` — UFD divisibility $`Q_0^{n-1} \mid R_0^n \Rightarrow Q_0 \mid R_0`$, purely algebraic discrete Parseval over $`M`$-th roots of unity, uniform horizon rigidity $`R_0 = Q_0`$, global uniqueness, and modular factorization.
  - `LeanProof/PolynomialPropagation.lean` — Exact congruence step (4.6), step advance (4.9), exact degree formula & switch margin bound (4.3)–(4.4), and zero-defect strong induction.
  - `LeanProof/SpectralGap.lean` — Mixed-radix perfect complements, exact real ratio identity (6.1), upper bound $`\le 2`$, recurrence (6.2), Chen's lower bound $`\ge \frac{3}{2}`$, and the $`(\frac{3}{2}, \frac{8}{5})`$ spectral gap exclusion.
  - `LeanProof/Audit.lean` — Runs `#print axioms` on all 20 main theorems.
- `LICENSE` — CC0 1.0 Universal (Public Domain Dedication).

---

## Reproducing the Verifications

### Python Verification Suite
```bash
python3 verify_proof.py
```

### Lean 4 Type-Checker Verification
Requires `elan` / Lean 4 (matching `lean_proof/lean-toolchain`):
```bash
cd lean_proof
lake exe cache get
lake build LeanProof LeanProof.Audit
```

---

## License & Contact

Dedicated to the public domain under **CC0 1.0 Universal** (`LICENSE`). Anyone is free to use, verify, extend, adapt, or incorporate these results without restriction or attribution requirement.

Contact: `cuiscal@gmail.com`
