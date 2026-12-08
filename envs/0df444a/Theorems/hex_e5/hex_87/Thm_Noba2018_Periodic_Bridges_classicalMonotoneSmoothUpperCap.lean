-- Prove2me | Theorems.hex_e5.hex_87.Thm_Noba2018_Periodic_Bridges_classicalMonotoneSmoothUpperCap
-- name    : Noba2018.Periodic.Bridges.classicalMonotoneSmoothUpperCap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:45:56.056043+00:00
-- url     : https://prove2.me/theorems/e587edff-588a-562c-a6d7-f7b9944a3cf4
-- title:
--   classicalMonotoneSmoothUpperCap
-- statement:
--   Pass the exact bounded classical estimate through the smooth right regularization and cofinal stopping limits, without first moments or a Standing hypothesis.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
open scoped Interval
noncomputable section
set_option autoImplicit false


/-- A monotone C² upper cap, equal to identity on the whole left of B
and constant from B+1 on. In particular its slope vanishes smoothly at the
capping level, so the exact capped transition expansion applies. -/

theorem Noba2018.Periodic.Bridges.classicalMonotoneSmoothUpperCap (B : ℝ) :
    ∃ c : ℝ → ℝ, ContDiff ℝ 2 c ∧ Monotone c ∧ (∀ t ≤ B, c t = t) ∧
      (∀ t ≥ B+1, c t = c (B+1)) ∧ ∀ t, c t = c (min t (B+1)) := by sorry
