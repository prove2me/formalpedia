-- Prove2me | Theorems.hex_de.hex_a4.Thm_Renaud2019_Parisian_Bridges_m4NegativeRecoveryStopping
-- name    : Renaud2019.Parisian.Bridges.m4NegativeRecoveryStopping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:02:25.871817+00:00
-- url     : https://prove2.me/theorems/dea41665-bcca-5fbf-a9f5-7127f92c74f8
-- title:
--   Negative recovery is a stopping time with zero contact
-- statement:
--   Use right-continuous upward passage and the absence of a positive jump across the level.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_72.hex_da.Thm_AvramDividend_Classical_upperPassage_stopping_rightCont_filtration
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The actual negative-start recovery is a usual-filtration stopping
time and its first contact has no positive overshoot. -/

theorem Renaud2019.Parisian.Bridges.m4NegativeRecoveryStopping {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (x : ℝ) (hx : x ≤ 0) :
    let T := firstUp L x 0
    IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0)) ∧
      ∀ ω, T ω < ⊤ → x+L.X (T ω).toNNReal ω = 0 := by sorry
