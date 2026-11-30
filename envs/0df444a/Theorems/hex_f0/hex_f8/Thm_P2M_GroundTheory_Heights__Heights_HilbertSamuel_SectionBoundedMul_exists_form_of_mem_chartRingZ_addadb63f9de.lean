-- Prove2me | Theorems.hex_f0.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_exists_form_of_mem_chartRingZ_addadb63f9de
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_exists_form_of_mem_chartRingZ_addadb63f9de
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:40.019678+00:00
-- url     : https://prove2.me/theorems/f0f86f17-0a1d-5353-b641-f518bb055288
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul exists form of mem chart Ring Z addadb63f9de: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul exists form
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul exists form of mem chart Ring Z addadb63f9de construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul exists form of mem chart Ring Z addadb63f9de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L93-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L93-L135

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBoundedMul
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_exists_form_of_mem_chartRingZ_addadb63f9de (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω}
    (hx : x ∈ chartRingZ y c) :
    ∃ (δ : K → ℕ) (e : MRing ι), IsMultiHomog e δ ∧ aeval y e = x * ∏ k, y ⟨k, c k⟩ ^ δ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBoundedMul».«exists_form_of_mem_chartRingZ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_exists_form_of_mem_chartRingZ_addadb63f9de
