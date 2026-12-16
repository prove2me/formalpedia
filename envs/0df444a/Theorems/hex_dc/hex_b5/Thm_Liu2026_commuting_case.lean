-- Prove2me | Theorems.hex_dc.hex_b5.Thm_Liu2026_commuting_case
-- name    : Liu2026.commuting_case
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:38:08.817144+00:00
-- url     : https://prove2.me/theorems/dcb5a8ae-9e1c-5fa0-87bb-be32b7662243
-- title:
--   Commuting case (Radon): real diagonal observables on n >= m+2 levels
-- statement:
--   For any x : Fin n -> R^m with n >= m + 2 there is a two-frame Q making each diagonal matrix diag(x_a j) a real scalar on Q.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Two further forms paragraph (Radon's theorem)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem commuting_case (m n : ℕ) (x : Fin n → Fin m → ℝ) (hn : m + 2 ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, IsFrame Q ∧
      ∀ j, ScalarOn Q (Matrix.diagonal (fun a => (x a j : ℂ))) := by
  sorry

end Liu2026
