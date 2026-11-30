-- Prove2me | Theorems.hex_e7.hex_76.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_exists_sheets_e7ade338ab36
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_exists_sheets_e7ade338ab36
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:41:01.33185+00:00
-- url     : https://prove2.me/theorems/e776090e-5331-5858-b8c8-7e47ddb9f4d5
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof exists sheets e7ade338ab36: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof exists sheets e7ade338ab36
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof exists sheets e7ade338ab36 construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof exists sheets e7ade338ab36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L229-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L229-L299

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX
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
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
variable {MS : Type} [TopologicalSpace MS] {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_exists_sheets_e7ade338ab36 {z : MS → X} {B : Set X} (hB : IsOpen B) (hz : ∀ p, z p ∈ B)
    (hcov : IsCoveringMap (B.codRestrict z hz)) {x₀ : X} (hx₀ : x₀ ∈ B)
    (hfin : (z ⁻¹' {x₀}).Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (σ : ι → X → MS) (W : Set X), IsOpen W ∧ x₀ ∈ W ∧
      (∀ i, ContinuousOn (σ i) W) ∧ (∀ y ∈ W, ∀ i, z (σ i y) = y) ∧
      (∀ y ∈ W, Set.BijOn (fun i => σ i y) Set.univ (z ⁻¹' {y})) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«exists_sheets» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_exists_sheets_e7ade338ab36
