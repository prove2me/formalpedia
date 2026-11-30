-- Prove2me | Theorems.hex_ef.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_log_det_gramVec_sum_2e514be13812
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_log_det_gramVec_sum_2e514be13812
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:45:07.713513+00:00
-- url     : https://prove2.me/theorems/efa044c5-c824-56cc-aa97-0edee9f23f5b
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements log det gram Vec sum 2e514be13812: P2 M Ground Theory Heights  Heights Nine Statements log det gram Vec sum 2e514be13812
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements log det gram Vec sum 2e514be13812 construction uses the P2 M Ground Theory Heights  Heights Nine Statements log det gram Vec sum 2e514be13812 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L72-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L72-L94

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {k : ℕ}
variable {ρ m : Type} [Fintype ρ] [Fintype m]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_log_det_gramVec_sum_2e514be13812 [DecidableEq ρ] [DecidableEq m] (v : ρ → Fin k → ℂ) (u : m → Fin k → ℂ) (h : LinearIndependent ℂ (Sum.elim v u)) :
    0 < (gramVec v).det.re ∧
      Real.log (gramVec (Sum.elim v u)).det.re =
        Real.log (gramVec v).det.re + Real.log (quotGram v u).det.re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«log_det_gramVec_sum» := P2M_GroundTheory_Heights__Heights_NineStatements_log_det_gramVec_sum_2e514be13812
