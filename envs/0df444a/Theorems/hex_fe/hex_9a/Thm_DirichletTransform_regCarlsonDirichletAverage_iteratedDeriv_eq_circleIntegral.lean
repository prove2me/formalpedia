-- Prove2me | Theorems.hex_fe.hex_9a.Thm_DirichletTransform_regCarlsonDirichletAverage_iteratedDeriv_eq_circleIntegral
-- name    : DirichletTransform.regCarlsonDirichletAverage_iteratedDeriv_eq_circleIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:07:30.880928+00:00
-- url     : https://prove2.me/theorems/fe9ad4c9-ec58-5c4b-858d-75f2fc30b489
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average iterated Deriv eq circle Integral
-- statement:
--   Carlson's Representation 5.11-2 on a circle, for every derivative order.
--   The native integral requires positive real parts of the Dirichlet parameters; no derivatives
--   of `f` on the boundary circle are assumed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L250-L267
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L250-L267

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

theorem DirichletTransform.regCarlsonDirichletAverage_iteratedDeriv_eq_circleIntegral
    (n : ℕ) {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (z : ι → ℂ)
    {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hz : Set.range z ⊆ ball c R) :
    regCarlsonDirichletAverage b z (iteratedDeriv n f) =
      (n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ s in C(c, R), regCarlsonResolvent n b z s * f s := by sorry
