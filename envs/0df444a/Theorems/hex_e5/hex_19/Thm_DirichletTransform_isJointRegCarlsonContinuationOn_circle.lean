-- Prove2me | Theorems.hex_e5.hex_19.Thm_DirichletTransform_isJointRegCarlsonContinuationOn_circle
-- name    : DirichletTransform.isJointRegCarlsonContinuationOn_circle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:56:55.858736+00:00
-- url     : https://prove2.me/theorems/e51935e6-d1c2-5021-aa5f-e8988b84be77
-- title:
--   Dirichlet Transform: is Joint Reg Carlson Continuation On circle
-- statement:
--   The circle construction supplies a domain-aware joint continuation on its
--   interior disk, ready for comparison and gluing with other local constructions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L104-L114
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L104-L114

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

theorem DirichletTransform.isJointRegCarlsonContinuationOn_circle (n : ℕ)
    {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) :
    IsJointRegCarlsonContinuationOn (ball c R) (iteratedDeriv n f)
      (fun p : (ι → ℂ) × (ι → ℂ) =>
        continuedRegCarlsonCauchyRepresentation n p.1 p.2 c R f) := by sorry
