-- Prove2me | Theorems.hex_eb.hex_1f.Thm_ElliottHalberstam_elliottHalberstamConjecture_iff
-- name    : ElliottHalberstam.elliottHalberstamConjecture_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:18.240314+00:00
-- url     : https://prove2.me/theorems/eb1f6cf8-2ad8-5f25-b3f3-9f69a4ca9c5d
-- title:
--   The Elliott–Halberstam conjecture, unfolded
-- statement:
--   Unfolded, the conjecture has exactly the shape of `ElliottHalberstamConjecture.elliott_halberstam` in formal-conjectures.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Basic.lean#L91-L97

import Mathlib
import Definitions.hex_56.hex_e8.Def_EH_BasicMore
import Definitions.hex_cf.hex_7f.Def_EH_Basic

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.elliottHalberstamConjecture_iff :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, θ < 1 → ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
        ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A := by sorry
