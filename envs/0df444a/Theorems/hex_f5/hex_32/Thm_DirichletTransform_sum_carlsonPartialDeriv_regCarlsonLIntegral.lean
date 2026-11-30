-- Prove2me | Theorems.hex_f5.hex_32.Thm_DirichletTransform_sum_carlsonPartialDeriv_regCarlsonLIntegral
-- name    : DirichletTransform.sum_carlsonPartialDeriv_regCarlsonLIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:24:25.260014+00:00
-- url     : https://prove2.me/theorems/f5327749-13a3-41c6-9da9-c92be2d60585
-- title:
--   Dirichlet Transform: sum carlson Partial Deriv reg Carlson LIntegral
-- statement:
--   Equation (2.9): the differential-difference identity for translations.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L79-L90
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L79-L90

module
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_carlsonPartialDeriv_regCarlsonLIntegral (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    ∑ i, carlsonPartialDeriv i (regCarlsonLIntegral t b) z =
      t * regCarlsonLIntegral (t - 1) b z + regCarlsonRIntegral (t - 1) b z := by sorry
