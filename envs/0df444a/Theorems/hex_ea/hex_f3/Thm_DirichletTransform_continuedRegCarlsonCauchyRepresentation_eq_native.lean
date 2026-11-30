-- Prove2me | Theorems.hex_ea.hex_f3.Thm_DirichletTransform_continuedRegCarlsonCauchyRepresentation_eq_native
-- name    : DirichletTransform.continuedRegCarlsonCauchyRepresentation_eq_native
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:49:04.136316+00:00
-- url     : https://prove2.me/theorems/eaf3776a-bf45-5337-aa79-2efae552babb
-- title:
--   Dirichlet Transform: continued Reg Carlson Cauchy Representation eq native
-- statement:
--   The circle expression recovers the native average on its convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L74-L87
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L74-L87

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

theorem DirichletTransform.continuedRegCarlsonCauchyRepresentation_eq_native (n : ℕ)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hz : Set.range z ⊆ ball c R) :
    continuedRegCarlsonCauchyRepresentation n b z c R f =
      regCarlsonDirichletAverage b z (iteratedDeriv n f) := by sorry
