-- Prove2me | Theorems.hex_dc.hex_a4.Thm_ascPochhammerTransform_comp_inverse
-- name    : ascPochhammerTransform_comp_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:17:26.868074+00:00
-- url     : https://prove2.me/theorems/dca4cde4-6b5c-5be8-9bca-d094576f3ca6
-- title:
--   asc Pochhammer Transform comp inverse: asc Pochhammer Transform comp inverse
-- statement:
--   The composition of the ascending Pochhammer transform and its inverse is the identity
--   linear map.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PochhammerTransform.lean#L303-L309
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PochhammerTransform.lean#L303-L309

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Definitions.hex_e4.hex_32.Def_Pochhammer_PochhammerTransform
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable (R : Type*) [CommRing R]

theorem ascPochhammerTransform_comp_inverse :
    (ascPochhammerTransform R).comp
      (ascPochhammerInverseTransform R) =
    LinearMap.id := by sorry
