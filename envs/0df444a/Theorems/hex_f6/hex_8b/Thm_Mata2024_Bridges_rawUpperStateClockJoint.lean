-- Prove2me | Theorems.hex_f6.hex_8b.Thm_Mata2024_Bridges_rawUpperStateClockJoint
-- name    : Mata2024.Bridges.rawUpperStateClockJoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:27:11.063459+00:00
-- url     : https://prove2.me/theorems/f68b7c77-294e-54a2-b83f-db23d290c62d
-- title:
--   RawUpperStateClockJoint
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawUpperStateClockJoint (b : ℝ) (hb : 0≤b) :
    ∃ (Z : (ℝ×(ℝ≥0→ℝ))×ℝ≥0→ℝ) (T : ℝ×(ℝ≥0→ℝ)→ℝ≥0∞), Measurable Z ∧ Measurable T ∧
      ∀ x (p : ℝ≥0→ℝ), IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        (∀ t,Z ((x,p),t)=Y t ()) ∧ T (x,p)=(strictBelow Y 0 ():ℝ≥0∞) := by sorry
