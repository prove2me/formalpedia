-- Prove2me | Theorems.hex_ec.hex_e4.Thm_DirichletTransform_hasDerivAt_regCarlsonRSlit_translate
-- name    : DirichletTransform.hasDerivAt_regCarlsonRSlit_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:50:33.730989+00:00
-- url     : https://prove2.me/theorems/ece4545e-08b0-4000-a9a5-7f28a4586aa1
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson RSlit translate
-- statement:
--   Scalar translation is differentiable wherever the translated nodes avoid the cut.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L159-L170
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L159-L170

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_regCarlsonRSlit_translate (t : ℂ) (b z : ι → ℂ) {x : ℂ}
    (hx : (fun i => x + z i) ∈ carlsonRSlitDomain) :
    HasDerivAt (fun y => regCarlsonRSlit t b (fun i => y + z i))
      (t * regCarlsonRSlit (t - 1) b (fun i => x + z i)) x := by sorry
