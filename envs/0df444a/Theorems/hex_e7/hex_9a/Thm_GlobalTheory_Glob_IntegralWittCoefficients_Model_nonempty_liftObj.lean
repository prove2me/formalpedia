-- Prove2me | Theorems.hex_e7.hex_9a.Thm_GlobalTheory_Glob_IntegralWittCoefficients_Model_nonempty_liftObj
-- name    : GlobalTheory.Glob.IntegralWittCoefficients.Model.nonempty_liftObj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:30:30.209853+00:00
-- url     : https://prove2.me/theorems/e79a1186-049a-5733-be05-cc04f535d1f6
-- title:
--   Model: nonempty lift Obj
-- statement:
--   The Model construction uses the nonempty lift Obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonemptyLiftObj.lean#L236-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonemptyLiftObj.lean#L236-L255

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_0a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyLiftObj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.Glob.IntegralWittCoefficients.Model
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric

theorem GlobalTheory.Glob.IntegralWittCoefficients.Model.nonempty_liftObj (D : D7) (u : D.what₂.Word) (s : D.what₂.Tau → ℂ)
    (hs : ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M), (∀ τ x, embT D τ x ∈ M) ∧ ∀ τ, ∃ t : M, (t : ℂ) = s τ ∧
      ellT D M τ = Submodule.span (𝓞 M) {t}) : Nonempty (LiftObj D (frameChain D u)) := by sorry
