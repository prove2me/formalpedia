-- Prove2me | Theorems.hex_ea.hex_38.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_coneOp_82b16f4c6b73
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_coneOp_82b16f4c6b73
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:31:42.299231+00:00
-- url     : https://prove2.me/theorems/ea380a74-522e-5d8f-b678-e26b0c478afb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract supp cone Op 82b16f4c6b73: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract sup
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract supp cone Op 82b16f4c6b73 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract supp cone Op 82b16f4c6b73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L339-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L339-L340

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
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_coneOp_82b16f4c6b73 (k : K) (f : (∀ k, Finset (ι k)) → Ω) : Supp y (coneOp y c k f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«supp_coneOp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_coneOp_82b16f4c6b73
