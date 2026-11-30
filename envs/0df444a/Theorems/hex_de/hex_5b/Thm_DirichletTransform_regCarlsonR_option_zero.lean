-- Prove2me | Theorems.hex_de.hex_5b.Thm_DirichletTransform_regCarlsonR_option_zero
-- name    : DirichletTransform.regCarlsonR_option_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:28:31.692999+00:00
-- url     : https://prove2.me/theorems/de5b2af7-1fea-5354-85c8-415a348eb687
-- title:
--   Dirichlet Transform: reg Carlson R option zero
-- statement:
--   Deleting a zero parameter from a regularized `R` polynomial. `Option ι`
--   distinguishes the deleted coordinate from the nonempty set of remaining coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L72-L87
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L72-L87

module
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonR_option_zero [Nonempty ι] (n : ℕ)
    {b : Option ι → ℂ} (hb : b none = 0) (z : Option ι → ℂ) :
    regCarlsonR n z b = regCarlsonR n (z ∘ some) (b ∘ some) := by sorry
