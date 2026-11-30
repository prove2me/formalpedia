-- Prove2me | Theorems.hex_df.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_det_pullQ_chart_23cfaa69b19b
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_det_pullQ_chart_23cfaa69b19b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:40:41.206504+00:00
-- url     : https://prove2.me/theorems/dfde1baa-db23-439a-9995-c896e7949aa1
-- title:
--   P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds det pull Q chart 23cfaa69b19b: P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds det pull Q chart 23cfaa69b19b
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds det pull Q chart 23cfaa69b19b construction uses the P2 M Ground Theory Heights  Heights Inter pullback Pushforward holds det pull Q chart 23cfaa69b19b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/HasStrictFDerivAtEquiv.lean#L111-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/HasStrictFDerivAtEquiv.lean#L111-L134

import Mathlib
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ab.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PullWMemFibre
import Definitions.hex_ae.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PullBad
import Definitions.hex_94.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_HasStrictFDerivAtEquiv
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
  Topology Filter Set
open GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {P' J' : Ideal (MRing ι')} {n : ℕ} (R : AnLogRes P' J' n) {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}

theorem P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_det_pullQ_chart_23cfaa69b19b (hv : IsBlockMap κ v) (Φ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    {x : R.X} {j k : Fin R.A.n} (hj : x ∈ (R.A.chart j).source) (hk : x ∈ (R.A.chart k).source)
    (h0 : Φ (segre (pullPt R v x)) 0 ≠ 0) :
    LinearMap.det (fderiv ℂ (pullQ R v Φ ∘ (R.A.chart j).symm) (R.A.chart j x) :
        (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) =
      LinearMap.det (fderiv ℂ (pullQ R v Φ ∘ (R.A.chart k).symm) (R.A.chart k x) :
        (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) *
      LinearMap.det (fderiv ℂ (R.A.chart k ∘ (R.A.chart j).symm) (R.A.chart j x) :
        (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pullbackPushforward_holds».«det_pullQ_chart» := P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_det_pullQ_chart_23cfaa69b19b
