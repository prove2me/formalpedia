-- Prove2me | Theorems.hex_f4.hex_28.Thm_GlobalTheory_Glob_IntegralWittCoefficients_Model_hP_smul
-- name    : GlobalTheory.Glob.IntegralWittCoefficients.Model.hP_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:30:21.311832+00:00
-- url     : https://prove2.me/theorems/f428b69e-17af-5cee-8ca4-be6e8cd905f3
-- title:
--   Model: h P smul
-- statement:
--   The Model construction uses the h P smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonemptyLiftObj.lean#L171-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NonemptyLiftObj.lean#L171-L177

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

theorem GlobalTheory.Glob.IntegralWittCoefficients.Model.hP_smul {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] (a : ℂ_[p] × ℂ_[p]) (x y : ι → ℂ_[p] × ℂ_[p]) :
    hP (fun k => a * x k) y = a * hP x y ∧ hP x (fun k => a * y k) = a.swap * hP x y := by sorry
