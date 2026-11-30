-- Prove2me | Theorems.hex_f7.hex_e4.Thm_DirichletTransform_sum_carlsonRTransformParameters
-- name    : DirichletTransform.sum_carlsonRTransformParameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:33.301743+00:00
-- url     : https://prove2.me/theorems/f7e4a2dc-8e5b-545b-9093-e7beb1aa2d07
-- title:
--   Dirichlet Transform: sum carlson RTransform Parameters
-- statement:
--   The sum of Carlson's transformed parameters is `1 - b i - n`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L43-L52
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L43-L52

module
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_carlsonRTransformParameters (n : ℕ) (i : ι) (b : ι → ℂ) :
    ∑ j, carlsonRTransformParameters n i b j = 1 - b i - n := by sorry
