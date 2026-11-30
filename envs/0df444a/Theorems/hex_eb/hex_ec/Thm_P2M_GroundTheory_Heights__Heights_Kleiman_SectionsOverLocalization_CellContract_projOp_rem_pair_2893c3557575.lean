-- Prove2me | Theorems.hex_eb.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_rem_pair_2893c3557575
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_rem_pair_2893c3557575
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:33:08.005956+00:00
-- url     : https://prove2.me/theorems/ebec2cf9-210d-5666-aacd-2e532f3c655d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op rem pair 2893c3557575: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op rem pair 2893c3557575 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op rem pair 2893c3557575 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L464-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L464-L486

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_rem_pair_2893c3557575 {f : (∀ k, Finset (ι k)) → Ω} {I : ∀ k, Finset (ι k)}
    (hI : Good y I) {T : Finset K} {j : K} (hj : j ∈ T) {i : ι j} (hi : i ∈ I j) (h2 : (I j).card = 2) :
    projOp y c T f (rem I ⟨j, i⟩) = if (∀ m ∈ T, m ≠ j → (I m).card = 1) then f (setC c T I) else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«projOp_rem_pair» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_rem_pair_2893c3557575
