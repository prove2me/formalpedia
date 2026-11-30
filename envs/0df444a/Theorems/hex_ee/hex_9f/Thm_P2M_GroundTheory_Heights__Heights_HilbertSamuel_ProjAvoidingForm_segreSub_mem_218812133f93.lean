-- Prove2me | Theorems.hex_ee.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_segreSub_mem_218812133f93
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_segreSub_mem_218812133f93
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:15:24.395471+00:00
-- url     : https://prove2.me/theorems/ee9f9b45-a9e6-5497-9a63-01d6c1885ec8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form segre Sub mem 218812133f93: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form segre Sub mem 218812133f93
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form segre Sub mem 218812133f93 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form segre Sub mem 218812133f93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L43-L46

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_segreSub_mem_218812133f93 (y : (Σ k, ι k) → Ω) {Q : MvPolynomial (Ix ((k : K) → ι k)) ℤ}
    (hQ : Q ∈ coordIdeal ℤ (segreCoords y)) : segreSub Q ∈ mCoordIdeal y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjAvoidingForm».«segreSub_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_segreSub_mem_218812133f93
