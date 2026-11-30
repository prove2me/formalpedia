-- Prove2me | Theorems.hex_f7.hex_36.Thm_SumsDifferences_pushEntropy_eq_log_card_of_uniform
-- name    : SumsDifferences.pushEntropy_eq_log_card_of_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:25:46.96498+00:00
-- url     : https://prove2.me/theorems/f7367fb1-44ee-496d-818f-96f0ad4faa2b
-- title:
--   Sums Differences: push Entropy eq log card of uniform
-- statement:
--   The entropy of a random variable whose law is uniform on its (nonempty) range.  Note that
--   this does *not* require the underlying law `p` to be uniform.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L129-L136
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L129-L136

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}

theorem SumsDifferences.pushEntropy_eq_log_card_of_uniform [DecidableEq α] {s : Finset ι} {p : ι → ℝ}
    {f : ι → α} {t : Finset α} (himg : s.image f = t)
    (hunif : ∀ a ∈ t, pushWeight s p f a = (#t : ℝ)⁻¹) :
    pushEntropy s p f = Real.log #t := by sorry
