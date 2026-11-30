-- Prove2me | Theorems.hex_f9.hex_e7.Thm_SumsDifferences_pushWeight_productLaw_pair
-- name    : SumsDifferences.pushWeight_productLaw_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:48:19.252136+00:00
-- url     : https://prove2.me/theorems/f9e74f96-36cf-4311-b555-9f1b0ac10117
-- title:
--   Sums Differences: push Weight product Law pair
-- statement:
--   The law of `(f(ω), g(λ))` under a product law is the product of the two laws.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L47-L58
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L47-L58

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι ν α β γ : Type*}

theorem SumsDifferences.pushWeight_productLaw_pair [DecidableEq α] [DecidableEq β] (Ω : Finset ι) (Λ : Finset ν)
    (p : ι → ℝ) (r : ν → ℝ) (f : ι → α) (g : ν → β) (a : α) (b : β) :
    pushWeight (Ω ×ˢ Λ) (productLaw p r) (fun z => (f z.1, g z.2)) (a, b)
      = pushWeight Ω p f a * pushWeight Λ r g b := by sorry
