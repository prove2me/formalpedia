-- Prove2me | Theorems.hex_fc.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_foldTensor_toSubSystem_fb1c4d0d43e7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_foldTensor_toSubSystem_fb1c4d0d43e7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:11.372046+00:00
-- url     : https://prove2.me/theorems/fc9151ac-5149-5338-b25d-2548dac67cf8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization fold Tensor to Sub System fb1c4d0d43e7: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization fold Tensor to Sub
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization fold Tensor to Sub System fb1c4d0d43e7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization fold Tensor to Sub System fb1c4d0d43e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FoldTensorToSubSystem.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FoldTensorToSubSystem.lean#L21-L28

import Mathlib
import Definitions.hex_65.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastMore
import Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_47.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FoldTensorToSubSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_foldTensor_toSubSystem_fb1c4d0d43e7 {n : ℕ} (L : Fin n → Kleiman.LineBundle S x) (l : List (Fin n))
    (Q : Kleiman.LineBundle S x) :
    (foldTensor L l Q).toSubSystem = l.foldl (fun P i => P.twist (L i).toSubSystem) Q.toSubSystem := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«foldTensor_toSubSystem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_foldTensor_toSubSystem_fb1c4d0d43e7
