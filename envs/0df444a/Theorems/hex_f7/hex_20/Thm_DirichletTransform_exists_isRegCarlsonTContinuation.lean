-- Prove2me | Theorems.hex_f7.hex_20.Thm_DirichletTransform_exists_isRegCarlsonTContinuation
-- name    : DirichletTransform.exists_isRegCarlsonTContinuation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:33:16.37045+00:00
-- url     : https://prove2.me/theorems/f720354e-f00e-5299-85a1-71dc85541f83
-- title:
--   Dirichlet Transform: exists is Reg Carlson TContinuation
-- statement:
--   The smooth-kernel Dirichlet continuation theorem supplies an entire regularized
--   T-continuation whenever the convex hull of the variables avoids zero. This proof does not
--   construct a contour representation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L146-L170
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L146-L170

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

theorem DirichletTransform.exists_isRegCarlsonTContinuation {z : ι → ℂ}
    (hz : z ∈ carlsonTVariableDomain) :
    ∃ G : (ι → ℂ) → ℂ, IsRegCarlsonTContinuation z G := by sorry
