-- Prove2me | Theorems.hex_eb.hex_4b.Thm_Mata2024_Bridges_singlePolicyPrefixVersion
-- name    : Mata2024.Bridges.singlePolicyPrefixVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.335121+00:00
-- url     : https://prove2.me/theorems/eb4baeb3-0161-56f3-9298-ec8ab34446bd
-- title:
--   Single Policy Prefix Version
-- statement:
--   Single Policy Prefix Version. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.singlePolicyPrefixVersion {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (A : ℝ≥0→Ω→ℝ) (hA : Adapted F A) :
    ∃ G : (t : ℝ≥0) → (Iic t → ℝ) → ℝ,
      (∀ t, Measurable (G t)) ∧ ∀ t, ∀ᵐ ω ∂P,
        A t ω = G t (fun s => M.X s.val ω) := by sorry
