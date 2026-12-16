-- Prove2me | Theorems.hex_e7.hex_f9.Thm_Liu2026_frame_exists
-- name    : Liu2026.frame_exists
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:27:43.260496+00:00
-- url     : https://prove2.me/theorems/e7f9cd8c-0e5f-52d7-9797-8dd9d660b6fc
-- title:
--   The case m = 0: two-frames exist for n >= 2
-- statement:
--   For n >= 2 there is an n x 2 matrix Q with Q^H Q = I.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Section 4 (the case m = 0)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem frame_exists (n : ℕ) (hn : 2 ≤ n) : ∃ Q : Matrix (Fin n) (Fin 2) ℂ, IsFrame Q := by
  sorry

end Liu2026
