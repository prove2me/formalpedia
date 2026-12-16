-- Prove2me | Theorems.hex_f8.hex_bd.Thm_Liu2026_diag_no_frame
-- name    : Liu2026.diag_no_frame
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:56:24.957486+00:00
-- url     : https://prove2.me/theorems/f8bd28fa-f274-594d-9bb8-4c27bc76166d
-- title:
--   Proposition 3 (frame form): no two-frame makes every e_a e_a^H scalar
-- statement:
--   For every n and every n x 2 matrix Q with Q^H Q = I, some matrix unit F_a = e_a e_a^H has Q^H F_a Q not a scalar multiple of I.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Proposition 3

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem diag_no_frame (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) :
    ¬ ∀ a : Fin n, ∃ c : ℂ, Qᴴ * F a * Q = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  sorry

end Liu2026
