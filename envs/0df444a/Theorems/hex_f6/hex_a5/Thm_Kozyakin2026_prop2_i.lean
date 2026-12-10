-- Prove2me | Theorems.hex_f6.hex_a5.Thm_Kozyakin2026_prop2_i
-- name    : Kozyakin2026.prop2_i
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:57:55.017001+00:00
-- url     : https://prove2.me/theorems/f6a592d4-1a70-519c-88f8-724c313e1abd
-- title:
--   Proposition 2(i) from Theorem 1 (Remark 1): non-singular pairs satisfy the uniform principle
-- statement:
--   Let $\mathcal A\subset M(N,M)$, $\mathcal B\subset M(M,N)$ be finite, let the norm be nonnegative and submultiplicative, and assume $\det(AB)\ne0$ (if $N\le M$) or $\det(BA)\ne0$ (if $N>M$) for all $A\in\mathcal A$, $B\in\mathcal B$. If (1) holds then (2) holds.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), Proposition 2(i) and Remark 1

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem prop2_i {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (h𝒜 : 𝒜.Finite) (hℬ : ℬ.Finite) (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ)
    (hnn : ∀ X, 0 ≤ nrm X) (hmul : ∀ X Y, nrm (X * Y) ≤ nrm X * nrm Y)
    (hns : (N ≤ M → ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A * B).det ≠ 0) ∧
      (M < N → ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (B * A).det ≠ 0))
    (h1 : Cond1 𝒜 ℬ nrm) : Cond2 𝒜 ℬ nrm := by sorry

end Kozyakin2026
