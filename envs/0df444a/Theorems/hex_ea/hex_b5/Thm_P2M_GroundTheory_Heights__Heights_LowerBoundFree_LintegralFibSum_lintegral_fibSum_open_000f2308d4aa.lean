-- Prove2me | Theorems.hex_ea.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_open_000f2308d4aa
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_open_000f2308d4aa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:35.957753+00:00
-- url     : https://prove2.me/theorems/eab5e225-7e7a-5ebd-be11-b999381d2caf
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum lintegral fib Sum open 000f2308d4aa: P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum lintegral fib Sum ope
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum lintegral fib Sum open 000f2308d4aa construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum lintegral fib Sum open 000f2308d4aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LintegralFibSum.lean#L71-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LintegralFibSum.lean#L71-L110

import Mathlib
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MeasureTheory Set Filter Function ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
variable {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_open_000f2308d4aa {O : Set (Fin e → ℂ)} (hO : IsOpen O) {Q : (Fin e → ℂ) → (Fin e → ℂ)}
    (hQ : ∀ u ∈ O, AnalyticAt ℂ Q u ∧
      LinearMap.det (fderiv ℂ Q u : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0)
    {h : (Fin e → ℂ) → ℝ} (hh : ∀ u, 0 ≤ h u) (hm : Measurable fun u : O => h u)
    (hfin : ∀ᵐ y, (O ∩ Q ⁻¹' {y}).Finite) :
    AEMeasurable (fun y => ENNReal.ofReal (fibSum O Q h y)) ∧
      ∫⁻ y, ENNReal.ofReal (fibSum O Q h y) = ∫⁻ u in O, ENNReal.ofReal (h u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LintegralFibSum».«lintegral_fibSum_open» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_lintegral_fibSum_open_000f2308d4aa
