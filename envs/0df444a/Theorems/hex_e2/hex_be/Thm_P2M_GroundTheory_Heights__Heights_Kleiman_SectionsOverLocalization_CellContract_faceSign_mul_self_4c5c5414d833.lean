-- Prove2me | Theorems.hex_e2.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_mul_self_4c5c5414d833
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_mul_self_4c5c5414d833
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:04:20.848849+00:00
-- url     : https://prove2.me/theorems/e2beb005-9bf2-55aa-b692-3f48ad45c9b2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract face Sign mul self 4c5c5414d833: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contra
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract face Sign mul self 4c5c5414d833 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract face Sign mul self 4c5c5414d833 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L104-L108

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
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
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_mul_self_4c5c5414d833 (I : ∀ k, Finset (ι k)) (k : K) (i : ι k) :
    faceSign I k i * faceSign I k i = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«faceSign_mul_self» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_mul_self_4c5c5414d833
