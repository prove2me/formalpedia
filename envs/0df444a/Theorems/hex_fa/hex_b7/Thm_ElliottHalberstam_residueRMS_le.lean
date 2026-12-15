-- Prove2me | Theorems.hex_fa.hex_b7.Thm_ElliottHalberstam_residueRMS_le
-- name    : ElliottHalberstam.residueRMS_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:27.816174+00:00
-- url     : https://prove2.me/theorems/fab76b4f-4bb2-5de5-8dff-cbc671be16a2
-- title:
--   Transfer to the original residues with a uniform error in each class
-- statement:
--   Transfer to the original residues with a uniform error in each class.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ResidueMeanSquare.lean#L92-L128

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.residueRMS_le {x : ℝ} (hx : 2 < x) (D : ℕ) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ x) :
    residueRMS x q ≤ 2 * (diagonalRoot x D q +
      (smallConductorMass x D q + 3 * Real.log x ^ 2)) := by sorry
