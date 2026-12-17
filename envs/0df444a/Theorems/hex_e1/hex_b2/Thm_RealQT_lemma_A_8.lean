-- Prove2me | Theorems.hex_e1.hex_b2.Thm_RealQT_lemma_A_8
-- name    : RealQT.lemma_A_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:49.195589+00:00
-- url     : https://prove2.me/theorems/e1b24765-84ad-59df-a884-4faeaaad5cc6
-- title:
--   Lemma A.8 — images of $\bar\Gamma^{(n)}$ absorb $\bar I^{(n)}$ and see $\bar J^{(k)}$ as $\bar J^{(n)}$ (corrected: image hypothesis)
-- statement:
--   Let $\tilde A=\bar\Gamma^{(n)}\{A\}$ be the image of a complex matrix $A\in\mathbb C^{d\times d}$ and $\bar I^{(n)}_d=\bar I^{(n)}\otimes\mathbb 1_d$, $\bar J^{(n)}_d=\bar J^{(n)}\otimes\mathbb 1_d$. Then
--
--   1. for $n\ge1$: $\tilde A=\bar I^{(n)}_d\tilde A=\tilde A\bar I^{(n)}_d=\bar I^{(n)}_d\tilde A\bar I^{(n)}_d$;
--   2. for $1\le k\le n$: $(\bar J^{(k)}\otimes I^{\otimes(n-k)})_d\,\tilde A=\bar J^{(n)}_d\,\tilde A$.
--
--   Images of $\bar\Gamma^{(n)}$ live inside the range of $\bar I^{(n)}_d$, where every partial phase $\bar J^{(k)}$ acts as the global one.
--
--   Differences from the source:
--   - correction: $\tilde A$ an $n$-fold special symmetric matrix (symmetric, commuting with $\bar J^{(n)}_d$) → $\tilde A=\bar\Gamma^{(n)}\{A\}$ for a complex matrix $A$; reason: false as printed for $n\ge2$: $\tilde A=\mathbb 1$ is symmetric and commutes with $\bar J^{(n)}_d$, but $\bar I^{(n)}_d\mathbb 1\ne\mathbb 1$ since $\bar I^{(n)}$ has rank 2; the proof uses $\tilde A=\bar I^{(n)}\otimes\operatorname{Re}A+\bar J^{(n)}\otimes\operatorname{Im}A$ with $A$ Hermitian (eq. (28)); for $n=1$ the Hermitian images are exactly the special symmetric matrices (Proposition A.3)
--   - generalization: $A$ Hermitian (the proof's preimages) → $A$ any complex matrix; reason: both identities hold for the image of every complex matrix; Hermitian $A$ is a special case
--   - correction: $\forall k\le n$ → $1\le k\le n$ ($n=k+m$); reason: $\bar J^{(0)}$ is undefined
--   - encoding: up to tensor-factor permutations → phase-left layout, the $k$ folds of $\bar J^{(k)}$ first; reason: by Corollary B.5 any choice of $k$ folds is equivalent
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 28 (PDF p. 28), Lemma A.8, eqs. (27a)–(27b)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Lemma A.8** (eqs. (27a)–(27b), p. 28; corrected hypothesis). For `Ã = Γ̄⁽ⁿ⁾{A}` the image of a
complex matrix (phase-left layout), with `Ī⁽ⁿ⁾_d = Ī⁽ⁿ⁾ ⊗ 1_d`:
(27a) `Ã = Ī⁽ⁿ⁾_d Ã = Ã Ī⁽ⁿ⁾_d = Ī⁽ⁿ⁾_d Ã Ī⁽ⁿ⁾_d` for `n ≥ 1`;
(27b) for `1 ≤ k ≤ n` (`n = k + m`), `(J̄⁽ᵏ⁾ ⊗ I^{⊗m})_d Ã = J̄⁽ⁿ⁾_d Ã`. -/
theorem lemma_A_8 {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (∀ n : ℕ, 1 ≤ n →
      nGamma n A = (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma n A ∧
      nGamma n A = nGamma n A * (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) ∧
      nGamma n A = (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma n A * (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ))) ∧
    (∀ k m : ℕ, 1 ≤ k →
      (Matrix.reindex (phaseAppend k m) (phaseAppend k m)
          (Jbar k ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℝ)) ⊗ₖ (1 : Matrix ι ι ℝ)) *
          nGamma (k + m) A =
        (Jbar (k + m) ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma (k + m) A) := by sorry

end RealQT
