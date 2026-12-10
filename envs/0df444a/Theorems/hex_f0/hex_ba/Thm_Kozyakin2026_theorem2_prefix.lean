-- Prove2me | Theorems.hex_f0.hex_ba.Thm_Kozyakin2026_theorem2_prefix
-- name    : Kozyakin2026.theorem2_prefix
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:57:05.605145+00:00
-- url     : https://prove2.me/theorems/f0ba8a42-1bdc-54b4-b1f2-04017253fdf1
-- title:
--   Theorem 2, Baire step: under (8), uniformly bounded tails on some prefix class
-- statement:
--   Let $\mathcal A$ (nonempty) and $\mathcal B$ be finite and satisfy (8). Then there are $k\ge1$, $X_1,\dots,X_k\in\mathcal A$ and $C$ such that every $X$-prefix sequence $\{A_n\}$ admits $\{B_n\}$ with $\|A_nB_n\cdots A_mB_m\|\le C$ for all $n\ge m\ge1$.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), proof of Theorem 2

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem theorem2_prefix {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (h𝒜 : 𝒜.Finite) (hℬ : ℬ.Finite) (hne : 𝒜.Nonempty) (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ)
    (h8 : Cond8 𝒜 ℬ nrm) :
    ∃ (k : ℕ) (X : Fin k → Matrix (Fin N) (Fin M) 𝕜), 1 ≤ k ∧ (∀ i, X i ∈ 𝒜) ∧
      ∃ C : ℝ, ∀ A : ℕ → Matrix (Fin N) (Fin M) 𝕜, (∀ i, A i ∈ 𝒜) → (∀ i : Fin k, A i = X i) →
        ∃ B : ℕ → Matrix (Fin M) (Fin N) 𝕜, (∀ i, B i ∈ ℬ) ∧
          ∀ m j, nrm (segProd A B m (j + 1)) ≤ C := by sorry

end Kozyakin2026
