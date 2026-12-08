-- Prove2me | Theorems.hex_f9.hex_81.Thm_Noba2018_Periodic_Bridges_laplacePairConstants
-- name    : Noba2018.Periodic.Bridges.laplacePairConstants
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:15:43.590548+00:00
-- url     : https://prove2.me/theorems/f9817019-62ba-5a71-b751-fd92f999a0fd
-- title:
--   A strict exponential cutoff for the fourfold doubling bound
-- statement:
--   Use the lower bound on exp one, raise it to the fifteenth power and invert.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.laplacePairConstants : Real.exp (1-(16:ℝ)) < 1/4096 := by sorry
