-- Prove2me | Theorems.hex_e4.hex_48.Thm_DirichletTransform_mem_carlsonResolventDomain_of_mem_sphere
-- name    : DirichletTransform.mem_carlsonResolventDomain_of_mem_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:48:40.073238+00:00
-- url     : https://prove2.me/theorems/e448b8b4-37dd-5f87-972e-5e14b9862653
-- title:
--   Dirichlet Transform: mem carlson Resolvent Domain of mem sphere
-- statement:
--   A circle surrounding all nodes avoids all their simplex affine combinations.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L31-L39
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L31-L39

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

theorem DirichletTransform.mem_carlsonResolventDomain_of_mem_sphere
    {c s : ℂ} {R : ℝ} {z : ι → ℂ}
    (hz : Set.range z ⊆ ball c R) (hs : s ∈ sphere c R) :
    (s, z) ∈ carlsonResolventDomain := by sorry
