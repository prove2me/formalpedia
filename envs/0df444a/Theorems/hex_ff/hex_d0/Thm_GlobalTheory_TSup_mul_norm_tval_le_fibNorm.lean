-- Prove2me | Theorems.hex_ff.hex_d0.Thm_GlobalTheory_TSup_mul_norm_tval_le_fibNorm
-- name    : GlobalTheory.TSup.mul_norm_tval_le_fibNorm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:10.315579+00:00
-- url     : https://prove2.me/theorems/ffd09c8f-1fe6-539b-b2e9-5280e77fd02d
-- title:
--   TSup: mul norm tval le fib Norm
-- statement:
--   The TSup construction uses the mul norm tval le fib Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulNormDualWeylTensorEvaluationLeFibreNorm.lean#L47-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulNormDualWeylTensorEvaluationLeFibreNorm.lean#L47-L82

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_4b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylOrthonormalBasisValuesAtUnitarySumSqLeOnStatement
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerProductFamilyMulOneDetStatement
import Definitions.hex_30.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylTensorEvaluationTranslateKroneckerStatement
import Definitions.hex_38.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulNormDualWeylTensorEvaluationLeFibreNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TSup
variable {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ}

theorem GlobalTheory.TSup.mul_norm_tval_le_fibNorm : ∀ (T : Type) [Fintype T] [DecidableEq T] (N : T → ℕ) (la : ∀ t, Fin (N t) → ℕ), (∀ t, Antitone (la t)) → ∀ (x : TIdx la → ℂ) (X : ∀ t, Matrix (Fin (N t)) (Fin (N t)) ℂ) (u : ∀ t, UN (N t)) (s : ℝ), 0 ≤ s → s * ‖tval la x (fun t => X t * (u t).1)‖ ≤ Real.sqrt (∑ I, ‖(fibY la s X *ᵥ x) I‖ ^ 2) := by sorry
