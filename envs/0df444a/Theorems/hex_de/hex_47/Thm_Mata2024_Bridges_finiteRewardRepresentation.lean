-- Prove2me | Theorems.hex_de.hex_47.Thm_Mata2024_Bridges_finiteRewardRepresentation
-- name    : Mata2024.Bridges.finiteRewardRepresentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:35:50.3926+00:00
-- url     : https://prove2.me/theorems/de470c40-6b5d-5ee7-aab7-19db90e76bfa
-- title:
--   Finite-horizon reward as an integral of expected payoff
-- statement:
--   The discounted running payoff of an admissible reserve is jointly integrable on a finite horizon. Fubini gives the integral of the expected payoff, and its extended-real signed representation is finite.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteRewardRepresentation {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (π : Policy Ω) (hπ : Admissible M q x π) (T : ℝ≥0)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0))
    (hW : ∀ u ≥ 0, ∀ v ≥ 0, |w u-w v| ≤ K*|u-v|) :
    let A (t : ℝ) (ω : Ω) := Real.exp (-q*t)*w (reserve M x π t.toNNReal ω)
    let Wp := ∫⁻ ω, ∫⁻ t in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (A t ω) ∂volume ∂P
    let Wn := ∫⁻ ω, ∫⁻ t in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (-A t ω) ∂volume ∂P
    let E (t : ℝ) := Real.exp (-q*t)*(∫ ω, w (reserve M x π t.toNNReal ω) ∂P)
    IntervalIntegrable E volume 0 (T:ℝ) ∧ Wp < ⊤ ∧ Wn < ⊤ ∧
      (Wp : EReal) - (Wn : EReal) = (((∫ t in (0:ℝ)..(T:ℝ), E t) : ℝ) : EReal) := by sorry
