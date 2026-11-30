-- Prove2me | Theorems.hex_ee.hex_58.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_holoOn_589b7f8b0f1f
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_holoOn_589b7f8b0f1f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:25.787134+00:00
-- url     : https://prove2.me/theorems/ee58c9ca-58a1-554c-beb9-9b3cf4582597
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot continuous At of holo On 589b7f8b0f1f: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot continuous At of ho
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot continuous At of holo On 589b7f8b0f1f construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot continuous At of holo On 589b7f8b0f1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L299-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L299-L305

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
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
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_holoOn_589b7f8b0f1f {W : Set X.U} {f : X.U → ℂ} (hf : X.A.HoloOn W f) {j : Fin X.A.n}
    {x : X.U} (hxj : x ∈ (X.A.chart j).source) (hxW : x ∈ W) : ContinuousAt f x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«continuousAt_of_holoOn» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_holoOn_589b7f8b0f1f
