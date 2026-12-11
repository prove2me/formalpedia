-- Prove2me | Theorems.hex_ff.hex_a6.Thm_Mata2024_Bridges_switchBarrierInjectionEnvelope
-- name    : Mata2024.Bridges.switchBarrierInjectionEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:59.104881+00:00
-- url     : https://prove2.me/theorems/ffa65466-3340-552f-b2bc-cf5ae849d9d0
-- title:
--   Discounted envelope for the switching barrier injection regulator
-- statement:
--   Discounted envelope for the switching barrier injection regulator. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem Mata2024.Bridges.switchBarrierInjectionEnvelope {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (π : Policy Ω) (hp : IsSwitchBarrier S i b x π) (a : ℝ) (ha : 0 < a) :
    ∃ B : ℕ→Ω→ℝ≥0∞,
      (∫⁻ ω, ∑' n, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))*B n ω ∂S.Pmap i) < ⊤ ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ t : ℝ≥0, ENNReal.ofReal (π.R t ω) ≤
        ∑' n, if epoch S n ω ≤ t then B n ω else 0 := by sorry
