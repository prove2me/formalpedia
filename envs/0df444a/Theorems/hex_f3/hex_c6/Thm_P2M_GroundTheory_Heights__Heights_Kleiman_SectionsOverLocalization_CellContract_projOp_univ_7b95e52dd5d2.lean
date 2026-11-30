-- Prove2me | Theorems.hex_f3.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_univ_7b95e52dd5d2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_univ_7b95e52dd5d2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:33:06.768676+00:00
-- url     : https://prove2.me/theorems/f3c6a2a1-3943-5a21-9044-bec8aeba768d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op univ 7b95e52dd5d2: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract pro
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op univ 7b95e52dd5d2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op univ 7b95e52dd5d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L594-L597
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L594-L597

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
omit [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_univ_7b95e52dd5d2 (f : (∀ k, Finset (ι k)) → Ω) {I : ∀ k, Finset (ι k)} (h : ∃ j, (I j).card ≠ 1) :
    projOp y c Finset.univ f I = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«projOp_univ» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_univ_7b95e52dd5d2
