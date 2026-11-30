-- Prove2me | Theorems.hex_ea.hex_f7.Thm_DirichletTransform_regCarlsonRContinued_aggregate
-- name    : DirichletTransform.regCarlsonRContinued_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:27:04.417134+00:00
-- url     : https://prove2.me/theorems/eaf75b56-9f83-5cc4-b8fe-58c5db4f174b
-- title:
--   Dirichlet Transform: reg Carlson RContinued aggregate
-- statement:
--   Equal-node aggregation for the entire regularized `R` function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Aggregation.lean#L28-L36
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Aggregation.lean#L28-L36

module
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.regCarlsonRContinued_aggregate {q : ι → κ} (hq : Function.Surjective q)
    (t : ℂ) {z : κ → ℂ} (hz : z ∈ carlsonRVariableDomain) (b : ι → ℂ) :
    regCarlsonRContinued t (z ∘ q) (fun i => hz (q i)) b =
      regCarlsonRContinued t z hz (stdSimplexAggregate q b) := by sorry
