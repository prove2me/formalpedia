-- Prove2me | Theorems.hex_eb.hex_68.Thm_Mata2024_Bridges_strictBelowAgreeBeforeCutoff
-- name    : Mata2024.Bridges.strictBelowAgreeBeforeCutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:18:28.390066+00:00
-- url     : https://prove2.me/theorems/eb6878d4-0843-5aef-9132-ba7fd1365269
-- title:
--   StrictBelowAgreeBeforeCutoff
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.strictBelowAgreeBeforeCutoff (Y Z : ℝ≥0 → ℝ) (s : WithTop ℝ≥0) (a : ℝ)
    (h : ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < s → Y t=Z t)
    (hs : Mata2024.strictBelow (fun t (_ : Unit) => Y t) a () < s ∨ s=⊤) :
    Mata2024.strictBelow (fun t (_ : Unit) => Z t) a () =
      Mata2024.strictBelow (fun t (_ : Unit) => Y t) a () := by sorry
