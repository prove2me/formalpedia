-- Prove2me | Theorems.hex_f3.hex_8a.Thm_DirichletTransform_two_pi_I_inv_mul_circleIntegral_carlsonCauchyKernel_zero
-- name    : DirichletTransform.two_pi_I_inv_mul_circleIntegral_carlsonCauchyKernel_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:25:37.826092+00:00
-- url     : https://prove2.me/theorems/f38a96cd-acb3-5c2d-a9ad-a5bdcc1dc40f
-- title:
--   Dirichlet Transform: two pi I inv mul circle Integral carlson Cauchy Kernel zero
-- statement:
--   Cauchy's integral formula at a Carlson affine combination contained in a circle.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L146-L153
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L146-L153

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.two_pi_I_inv_mul_circleIntegral_carlsonCauchyKernel_zero
    {c : ℂ} {R : ℝ} {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball c R))
    (z : ι → ℂ) {u : ι → ℝ} (hu : carlsonAffineForm z u ∈ ball c R) :
    (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∮ s in C(c, R), carlsonCauchyKernel 0 z u s * f s) =
      f (carlsonAffineForm z u) := by sorry
