-- Prove2me | Theorems.hex_f4.hex_f4.Thm_DirichletTransform_isRegCarlsonContinuation_continuedRegCarlsonCauchyRepresentation
-- name    : DirichletTransform.isRegCarlsonContinuation_continuedRegCarlsonCauchyRepresentation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:49:51.990347+00:00
-- url     : https://prove2.me/theorems/f4f420b7-318e-5103-ac91-042127fd62e8
-- title:
--   Dirichlet Transform: is Reg Carlson Continuation continued Reg Carlson Cauchy Representation
-- statement:
--   Carlson's circle-Cauchy expression is an entire regularized continuation,
--   for every derivative order; no boundary derivatives are required.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L91-L100
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L91-L100

module
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isRegCarlsonContinuation_continuedRegCarlsonCauchyRepresentation (n : ℕ)
    {z : ι → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hz : Set.range z ⊆ ball c R) :
    IsRegCarlsonContinuation (iteratedDeriv n f) z
      (fun b => continuedRegCarlsonCauchyRepresentation n b z c R f) := by sorry
