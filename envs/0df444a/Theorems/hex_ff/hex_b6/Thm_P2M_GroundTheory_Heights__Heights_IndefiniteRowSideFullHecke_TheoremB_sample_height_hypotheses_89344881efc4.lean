-- Prove2me | Theorems.hex_ff.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_height_hypotheses_89344881efc4
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_height_hypotheses_89344881efc4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:46.241066+00:00
-- url     : https://prove2.me/theorems/ffb61b0e-3583-5bb9-9163-50423119dbec
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample height hypotheses 89344881efc4: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample height hypotheses 89344881efc4 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Theorem B sample height hypotheses 89344881efc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1027-L1056
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SecondVolumeConstantNonneg.lean#L1027-L1056

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_height_hypotheses_89344881efc4 (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    let V := sampleSystem a ha₀ ha₁
    IsRatVec lamG ∧ ‖lamG‖ ≤ 1 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ V.ta0 1 ∧ IsRatNum ((1 / 4 : ℝ) ^ 2) ∧
      (∀ τ, (1 / 4 : ℝ) ≤ ncGap 1 lamG τ) ∧
      (∀ τ i, i + 1 < 2 → i + 1 ≠ 1 → (1 : ℝ) ≤ gapAtIndex lamG τ i) ∧ V.arithNef 2 lamG ((1 / 4) ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«TheoremB».«sample_height_hypotheses» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_height_hypotheses_89344881efc4
