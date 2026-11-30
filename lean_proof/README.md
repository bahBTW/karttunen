# Lean 4 Formalization (`LeanProof`)

This directory contains the Lean 4 (`v4.37.0-rc1`) and Mathlib4 formalization of Antti Karttunen's unitary and squarefree divisor-sum conjectures. See [the repository README](../README.md) for the mathematical statements, module overview, and theorem index.

## Quick Build & Axiom Check

```bash
lake exe cache get
lake build
```

All exported theorems in `LeanProof/Karttunen.lean` verify with zero `sorry`, zero `admit`, zero `native_decide`, zero real-number imports, and depend solely on the standard axioms `[propext, Classical.choice, Quot.sound]`.
