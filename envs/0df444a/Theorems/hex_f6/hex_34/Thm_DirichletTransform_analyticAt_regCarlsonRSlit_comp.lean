-- Prove2me | Theorems.hex_f6.hex_34.Thm_DirichletTransform_analyticAt_regCarlsonRSlit_comp
-- name    : DirichletTransform.analyticAt_regCarlsonRSlit_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:50:23.071933+00:00
-- url     : https://prove2.me/theorems/f634a294-4c5c-5e15-b21f-c4e95e98bae7
-- title:
--   Dirichlet Transform: analytic At reg Carlson RSlit comp
-- statement:
--   A pointwise composition interface for arbitrary complex normed parameter spaces.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L158-L175
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L158-L175

module
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.analyticAt_regCarlsonRSlit_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) :
    AnalyticAt ℂ (fun q => regCarlsonRSlit (t q) (b q) (z q)) p := by sorry
