# An Elementary Proof and Lean 4 Formalization of Karttunen's Divisor-Sum Conjectures

**Author:** José Antônio Costa Pedron (Blumenau, SC, Brazil) · ORCID: [0009-0004-6643-2428](https://orcid.org/0009-0004-6643-2428) · `joseantoniocostapedron@gmail.com`

- **Paper (PDF):** [paper/karttunen_oeis_a401714.pdf](paper/karttunen_oeis_a401714.pdf)
- **LaTeX Source:** [paper/karttunen_oeis_a401714.tex](paper/karttunen_oeis_a401714.tex)
- **Lean 4 Formalization:** [`lean_proof/`](lean_proof/)

---

## Overview

For a positive integer $n$, let:

- $\mathrm{rad}(n)$ ([OEIS A007947](https://oeis.org/A007947)) be the squarefree kernel (radical) of $n$,
- $m(n) = n / \mathrm{rad}(n)$ ([OEIS A003557](https://oeis.org/A003557)),
- $q(n)$ ([OEIS A053669](https://oeis.org/A053669)) be the least prime not dividing $n$,
- $\sigma^*(n)$ ([OEIS A034448](https://oeis.org/A034448)) be the sum of unitary divisors of $n$,
- $\sigma_{\mathrm{sf}}(n)$ ([OEIS A048250](https://oeis.org/A048250)) be the sum of squarefree divisors of $n$.

This repository contains a completely elementary proof — using only finite rational arithmetic, with no logarithms, infinite series, or analytic prime bounds — together with a machine-checked **Lean 4** (`v4.37.0-rc1`) and **Mathlib4** formalization of Antti Karttunen's conjectures ([OEIS A401714](https://oeis.org/A401714), [A401715](https://oeis.org/A401715), [A363082](https://oeis.org/A363082), [A389216](https://oeis.org/A389216), and [A325977](https://oeis.org/A325977)), as well as two sharper structural results:

### Main Results

#### Theorem 1 (Karttunen's Inequality & OEIS Conjectures)

For every positive integer $n$, if $n / \mathrm{rad}(n) < q(n)$, then

```math
\sigma^*(n) + \sigma_{\mathrm{sf}}(n) \ge 2n.
```

As immediate corollaries:
- $\mathrm{A401714}(n) \le \mathrm{A401715}(n)$ for all $n \ge 1$ (first differing at $n = 240$, where $m(240) = 8 > 7 = q(240)$ while $\sigma^*(240) + \sigma_{\mathrm{sf}}(240) = 480 = 2 \cdot 240$),
- $\mathrm{A363082} \subseteq \mathrm{A389216}$, and $\mathrm{A325977}(\mathrm{A363082}(n)) \ge 0$ for all $n \ge 1$.

#### Theorem 2 (Exact Equality Classification)

Under $m(n) < q(n)$,

```math
\sigma^*(n) + \sigma_{\mathrm{sf}}(n) = 2n \iff n \in \{1, 4, 24\}.
```

#### Theorem 3 (Sharp Unitary Abundance Threshold)

Under $m(n) < q(n)$, if $q(n) \ge 17$, then unitary divisors alone force strict abundance:

```math
\sigma^*(n) > 2n.
```

This threshold is sharp: at $q(n) = 13$, $n = 12 \cdot 2310 = 27720 = 2^3 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11$ (where $2310 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11$) satisfies $m(27720) = 12 < 13 = q(27720)$ with $\sigma^*(27720) / 27720 = 144 / 77 < 2$.

---

## Repository Structure

```text
.
├── .gitignore
├── README.md
├── paper/
│   ├── karttunen_oeis_a401714.tex      # amsart manuscript
│   └── karttunen_oeis_a401714.pdf      # compiled 13-page PDF
└── lean_proof/
    ├── lean-toolchain                  # leanprover/lean4:v4.37.0-rc1
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── LeanProof.lean
    └── LeanProof/
        ├── Defs.lean                   # 981 lines: OEIS defs, primorial reduction, P_k / P_j bound
        ├── GeneralCase.lean            # 486 lines: purely rational proof for omega(m) >= 7
        └── Karttunen.lean              # 1906 lines: finite prefix bounds, omega(m) <= 6, main theorems
```

---

## Lean 4 Theorem Index (`namespace Karttunen`)

All five exported theorems reside in [`lean_proof/LeanProof/Karttunen.lean`](lean_proof/LeanProof/Karttunen.lean) (`leanprover/lean4:v4.37.0-rc1`), contain zero `sorry`, `admit`, `native_decide`, or real-number imports (`Mathlib.Data.Real`), and depend solely on the standard axioms `[propext, Classical.choice, Quot.sound]`:

| Result | Lean 4 Symbol (`Karttunen.*`) | Summary |
| :--- | :--- | :--- |
| Theorem 1 | `Karttunen.karttunen_conjecture` | `0 < n → mPart n < leastNonDivPrime n → 2 * n ≤ sigmaStar n + sigmaSqfree n` |
| Corollary 1a | `Karttunen.karttunen_oeis_A401714_le_A401715` | `0 < n → A401714 n ≤ A401715 n` |
| Corollary 1b | `Karttunen.karttunen_oeis_A363082_sub_A389216` | `inA363082 n → inA389216 n` |
| Theorem 2 | `Karttunen.karttunen_equality_cases` | `sigmaStar n + sigmaSqfree n = 2 * n ↔ n = 1 ∨ n = 4 ∨ n = 24` |
| Theorem 3 | `Karttunen.karttunen_unitary_abundant` | `17 ≤ leastNonDivPrime n → 2 * n < sigmaStar n` |

---

## Reproducing the Verification

### Lean 4 Proof & Axiom Check

With [`elan`](https://github.com/leanprover/elan) installed:

```bash
cd lean_proof
lake exe cache get
lake build
```

To inspect the axioms used by all five exported theorems:

```bash
lake env lean --stdin <<'EOF'
import LeanProof.Karttunen
#print axioms Karttunen.karttunen_conjecture
#print axioms Karttunen.karttunen_oeis_A401714_le_A401715
#print axioms Karttunen.karttunen_oeis_A363082_sub_A389216
#print axioms Karttunen.karttunen_equality_cases
#print axioms Karttunen.karttunen_unitary_abundant
EOF
```

Expected output for every theorem: `[propext, Classical.choice, Quot.sound]`.

### LaTeX Paper

```bash
cd paper
pdflatex karttunen_oeis_a401714.tex
pdflatex karttunen_oeis_a401714.tex
```

---

## AI Assistance Disclosure

During the preparation of this project, AI-based assistance (the Gemini/Antigravity language-model assistant) was used to support mathematical exploration, proof-strategy development, formalization in Lean 4 and Mathlib, and LaTeX/manuscript editing, based on prompts, drafts, and verification criteria supplied by the author. The author independently verified every proof, calculation, and Lean 4 formalization artifact and assumes sole responsibility for the scientific content and accuracy of this work.
