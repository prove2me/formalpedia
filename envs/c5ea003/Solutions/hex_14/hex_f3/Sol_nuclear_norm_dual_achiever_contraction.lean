-- Prove2me | solution 1 for nuclear_norm_dual_achiever_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Harry_Xu
-- created : 2026-06-21T22:06:54.181413+00:00
-- url     : https://prove2.me/submissions/a3c80c60-8cfd-420c-a148-113ae41afec8

import Theorems.hex_2c.hex_e5.Thm_matrix_svd_exists
import Theorems.hex_5b.hex_7f.Thm_sign_matrix_inner_eq_nuclear_norm
import Theorems.hex_5f.hex_4c.Thm_sign_matrix_spectral_norm_le_one
import Definitions.hex_10.hex_13.Def_matrix_completion_tangent
import Definitions.hex_94.hex_32.Def_matrix_completion_svd

open MatrixCompletion

theorem solution {n₁ n₂ : ℕ} (N : Matrix (Fin n₁) (Fin n₂) ℝ) :
    ∃ Z : Matrix (Fin n₁) (Fin n₂) ℝ,
      spectralNorm Z ≤ 1 ∧ matrixInner Z N = nuclearNorm N := by
  obtain ⟨r, S, _⟩ := matrix_svd_exists N
  exact ⟨signMatrix S, sign_matrix_spectral_norm_le_one S, sign_matrix_inner_eq_nuclear_norm S⟩
