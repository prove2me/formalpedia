-- Prove2me | Theorems.hex_dd.hex_06.Thm_DirichletTransform_regCarlsonLSlit_aggregate
-- name    : DirichletTransform.regCarlsonLSlit_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:34:43.241411+00:00
-- url     : https://prove2.me/theorems/dd0680a3-56c4-5a0d-bc67-82c3572348c4
-- title:
--   Dirichlet Transform: reg Carlson LSlit aggregate
-- statement:
--   Equal nodes may be combined by any surjective partition, on the full slit domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L26-L41
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean#L26-L41

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_53.hex_c9.Def_Carlson_L_SlitProperties
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_aggregate {κ : Type*} [Fintype κ]
    {q : ι → κ} (hq : Function.Surjective q) (t : ℂ) (b : ι → ℂ)
    {z : κ → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonLSlit t b (z ∘ q) = regCarlsonLSlit t (stdSimplexAggregate q b) z := by sorry
