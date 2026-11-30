-- Prove2me | Theorems.hex_eb.hex_c4.Thm_DirichletTransform_carlsonUnweightedAverage_perm
-- name    : DirichletTransform.carlsonUnweightedAverage_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:41:43.715139+00:00
-- url     : https://prove2.me/theorems/ebc4674d-828f-521f-b860-e9050106d478
-- title:
--   Dirichlet Transform: carlson Unweighted Average perm
-- statement:
--   Permuting the nodes does not change the unweighted Carlson average.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L74-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L74-L95

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonUnweightedAverage_perm (z : ι → ℂ) (f : ℂ → ℂ)
    (σ : Equiv.Perm ι) :
    carlsonUnweightedAverage (z ∘ σ) f = carlsonUnweightedAverage z f := by sorry
