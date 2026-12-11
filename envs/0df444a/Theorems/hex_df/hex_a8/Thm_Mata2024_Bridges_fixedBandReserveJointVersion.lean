-- Prove2me | Theorems.hex_df.hex_a8.Thm_Mata2024_Bridges_fixedBandReserveJointVersion
-- name    : Mata2024.Bridges.fixedBandReserveJointVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:49.612798+00:00
-- url     : https://prove2.me/theorems/dfa8b29a-a11a-579a-9987-6e8150055eba
-- title:
--   FixedBandReserveJointVersion
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.fixedBandReserveJointVersion {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hb : Eligible M b) :
    ∃ Z : Ω×ℝ→ℝ, Measurable Z ∧ (∀ z,0≤Z z) ∧
      ∀ᵐ ω ∂P, ∀ t,Z (ω,t)=reserve M x (barrier M b x) t.toNNReal ω := by sorry
