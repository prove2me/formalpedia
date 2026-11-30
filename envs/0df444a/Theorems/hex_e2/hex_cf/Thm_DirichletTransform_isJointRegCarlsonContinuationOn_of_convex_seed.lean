-- Prove2me | Theorems.hex_e2.hex_cf.Thm_DirichletTransform_isJointRegCarlsonContinuationOn_of_convex_seed
-- name    : DirichletTransform.isJointRegCarlsonContinuationOn_of_convex_seed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:04:25.026054+00:00
-- url     : https://prove2.me/theorems/e2cf0e95-46ca-5cc2-a2cc-ab20c71842ac
-- title:
--   Dirichlet Transform: is Joint Reg Carlson Continuation On of convex seed
-- statement:
--   Recognize native agreement throughout a star-convex scalar domain from
--   agreement on a convex open seed containing its star center. Joint holomorphy
--   on the full product domain is a hypothesis, not an existence conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L123-L149
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L123-L149

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isJointRegCarlsonContinuationOn_of_convex_seed
    {D V : Set ℂ} {c : ℂ} (hDo : IsOpen D) (hDc : StarConvex ℝ c D)
    (hVo : IsOpen V) (hVc : Convex ℝ V) (hc : c ∈ V) (hVD : V ⊆ D)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    {F : ((ι → ℂ) × (ι → ℂ)) → ℂ}
    (hF : AnalyticOnNhd ℂ F {p | Set.range p.2 ⊆ D})
    (hseed : ∀ z, Set.range z ⊆ V → ∀ b ∈ mvBetaConvergent,
      F (b, z) = regCarlsonDirichletAverage b z f) :
    IsJointRegCarlsonContinuationOn D f F := by sorry
