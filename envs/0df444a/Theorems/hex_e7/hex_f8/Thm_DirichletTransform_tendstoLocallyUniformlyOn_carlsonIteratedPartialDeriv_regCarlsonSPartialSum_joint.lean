-- Prove2me | Theorems.hex_e7.hex_f8.Thm_DirichletTransform_tendstoLocallyUniformlyOn_carlsonIteratedPartialDeriv_regCarlsonSPartialSum_joint
-- name    : DirichletTransform.tendstoLocallyUniformlyOn_carlsonIteratedPartialDeriv_regCarlsonSPartialSum_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:31.91361+00:00
-- url     : https://prove2.me/theorems/e7f82015-2f4e-5661-be47-97222a77aa92
-- title:
--   Dirichlet Transform: tendsto Locally Uniformly On carlson Iterated Partial Deriv reg Carlson SPartial Sum joint
-- statement:
--   All mixed parameter/node derivatives of the partial sums converge locally uniformly.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L86-L94
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L86-L94

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.tendstoLocallyUniformlyOn_carlsonIteratedPartialDeriv_regCarlsonSPartialSum_joint
    (is : List (Sum ι ι)) :
    TendstoLocallyUniformlyOn (fun N => carlsonIteratedPartialDeriv is
      (fun q : Sum ι ι → ℂ => regCarlsonSPartialSum N (fun i => q (.inr i)) (fun i => q (.inl i))))
      (carlsonIteratedPartialDeriv is (fun q : Sum ι ι → ℂ =>
        regCarlsonSSeries (fun i => q (.inr i)) (fun i => q (.inl i)))) Filter.atTop Set.univ := by sorry
