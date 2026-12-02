-- Prove2me | Theorems.hex_e3.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_two_mul_card_cm_b8da9c6495b5
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_two_mul_card_cm_b8da9c6495b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:50.791142+00:00
-- url     : https://prove2.me/theorems/e3ab83ff-e83c-51f1-a6c9-26a33d006986
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum finrank eq two mul card cm b8da9c6495b5: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum finrank eq two mul card cm b8da9c
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum finrank eq two mul card cm b8da9c6495b5 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum finrank eq two mul card cm b8da9c6495b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L55-L57

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexConjugate ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.HermDatum
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
  (A : HermDatum Em Ψ N j)
include A

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_two_mul_card_cm_b8da9c6495b5 : Module.finrank ℚ Em = 2 * Fintype.card Ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«finrank_eq_two_mul_card_cm» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_two_mul_card_cm_b8da9c6495b5
