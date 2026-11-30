-- Prove2me | Theorems.hex_df.hex_51.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_e_transform_b3ac942d1f16
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_e_transform_b3ac942d1f16
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:55:40.022213+00:00
-- url     : https://prove2.me/theorems/df514c85-96b5-5ed0-bafc-93c917d78ec2
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S e transform b3ac942d1f16: P2 M Ground Theory Heights  Heights Effective HS Division Near S e transform b3ac942d1f16
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S e transform b3ac942d1f16 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S e transform b3ac942d1f16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSChart.lean#L66-L70

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
variable (X : EmbDatum D)

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_e_transform_b3ac942d1f16 (k : Fin X.N) (j c : Fin X.A.n) (x : X.U)
    (hx : x ∈ (X.A.chart j).source ∩ (X.A.chart c).source) :
    X.e k j x = X.L.g j c x * X.e k c x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«e_transform» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_e_transform_b3ac942d1f16
