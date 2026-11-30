-- Prove2me | Theorems.hex_e6.hex_7b.Thm_DirichletTransform_regCarlsonLSlit_empty
-- name    : DirichletTransform.regCarlsonLSlit_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:55:45.419594+00:00
-- url     : https://prove2.me/theorems/e67be454-7624-5817-abc9-b8b68ae31aaa
-- title:
--   Dirichlet Transform: reg Carlson LSlit empty
-- statement:
--   The Dirichlet Transform construction uses the reg Carlson LSlit empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L140-L144
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean#L140-L144

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_empty [IsEmpty ι] (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) : regCarlsonLSlit t b z = 0 := by sorry
