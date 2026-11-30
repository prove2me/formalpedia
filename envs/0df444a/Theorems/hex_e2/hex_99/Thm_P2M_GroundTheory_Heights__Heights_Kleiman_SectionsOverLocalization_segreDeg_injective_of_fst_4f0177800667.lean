-- Prove2me | Theorems.hex_e2.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreDeg_injective_of_fst_4f0177800667
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreDeg_injective_of_fst_4f0177800667
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:42.75692+00:00
-- url     : https://prove2.me/theorems/e2999f1a-4c92-5b9a-8791-0ac3e4c38e5a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Deg injective of fst 4f0177800667: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Deg injecti
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Deg injective of fst 4f0177800667 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Deg injective of fst 4f0177800667 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreLiftValEqAndIsWeightedHomogeneous.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreLiftValEqAndIsWeightedHomogeneous.lean#L24-L31

import Mathlib
import Definitions.hex_57.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailBis
import Definitions.hex_ca.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftValEqAndIsWeightedHomogeneous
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
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime blockWeight)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {F : Type} [Field F]
omit [Fintype K] [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreDeg_injective_of_fst_4f0177800667 {b b' : Unit ⊕ K → ℕ} (h₀ : b' (Sum.inl ()) = b (Sum.inl ()))
    (h : segreDeg b' = segreDeg b) : b' = b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreDeg_injective_of_fst» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreDeg_injective_of_fst_4f0177800667
