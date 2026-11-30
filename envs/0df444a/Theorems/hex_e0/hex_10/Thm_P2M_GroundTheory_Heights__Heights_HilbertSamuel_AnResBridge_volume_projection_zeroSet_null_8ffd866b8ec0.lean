-- Prove2me | Theorems.hex_e0.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_volume_projection_zeroSet_null_8ffd866b8ec0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_volume_projection_zeroSet_null_8ffd866b8ec0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:19:30.182286+00:00
-- url     : https://prove2.me/theorems/e010195c-a3a8-5a19-afe3-8a6b27b3a19d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge volume projection zero Set null 8ffd866b8ec0: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge volume projection zero S
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge volume projection zero Set null 8ffd866b8ec0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge volume projection zero Set null 8ffd866b8ec0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeNull.lean#L58-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeNull.lean#L58-L149

import Mathlib
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_ef.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeFlat
import Definitions.hex_fa.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeNull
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter Set
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ} (R : AnRes P J e)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_volume_projection_zeroSet_null_8ffd866b8ec0 (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
    (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (j : Fin R.A.n) :
    volume ((R.A.chart j).target ∩
      (R.A.chart j).symm ⁻¹' {x | Ψ (segre (R.lift x x)) 0 = 0}) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«volume_projection_zeroSet_null» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_volume_projection_zeroSet_null_8ffd866b8ec0
