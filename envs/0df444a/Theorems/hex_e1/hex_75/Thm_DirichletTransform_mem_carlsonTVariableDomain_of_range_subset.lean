-- Prove2me | Theorems.hex_e1.hex_75.Thm_DirichletTransform_mem_carlsonTVariableDomain_of_range_subset
-- name    : DirichletTransform.mem_carlsonTVariableDomain_of_range_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:04:23.292927+00:00
-- url     : https://prove2.me/theorems/e175ea15-fd6b-5cd2-bbb0-49c9203aa554
-- title:
--   Dirichlet Transform: mem carlson TVariable Domain of range subset
-- statement:
--   Any convex zero-avoiding set containing all variables certifies membership in the
--   intrinsic T-variable domain.  Carlson applies this with an open half-plane not containing
--   zero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L50-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L50-L54

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.mem_carlsonTVariableDomain_of_range_subset {H : Set ℂ}
    (hH : Convex ℝ H) (hzero : (0 : ℂ) ∉ H) {z : ι → ℂ}
    (hz : Set.range z ⊆ H) : z ∈ carlsonTVariableDomain := by sorry
