-- Prove2me | Theorems.hex_fc.hex_0c.Thm_DirichletTransform_eval_carlsonAssociatedRecurrenceJointPolynomial
-- name    : DirichletTransform.eval_carlsonAssociatedRecurrenceJointPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:56.905292+00:00
-- url     : https://prove2.me/theorems/fc0c0df7-89b5-5cfb-890d-a603a2bb81e6
-- title:
--   Dirichlet Transform: eval carlson Associated Recurrence Joint Polynomial
-- statement:
--   Specialization recovers the existing division-free recurrence coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/JointCoefficients.lean#L60-L66
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Recurrence/JointCoefficients.lean#L60-L66

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_21.hex_c6.Def_SeveralComplexVariables_PolynomialDerivatives
public import Definitions.hex_95.hex_14.Def_Carlson_R_Recurrence_JointCoefficients
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.eval_carlsonAssociatedRecurrenceJointPolynomial (n : ℕ) (a : ℂ) (b z : ι → ℂ) :
    (carlsonAssociatedRecurrenceJointPolynomial (ι := ι) n).eval (carlsonRecurrencePoint a b z) =
      (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z := by sorry
