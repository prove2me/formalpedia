-- Prove2me | Theorems.hex_ef.hex_48.Thm_SumsDifferences_CoupledEntropy_pushWeight_mul
-- name    : SumsDifferences.CoupledEntropy.pushWeight_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:25:27.681773+00:00
-- url     : https://prove2.me/theorems/ef485e0a-3e34-4297-8437-bdf36c08389b
-- title:
--   Coupled Entropy: push Weight mul
-- statement:
--   `f * g` is the law of `x + y` under the product of `f` and `g`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L218-L222
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L218-L222

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledEntropy.pushWeight_mul (f g : AddMonoidAlgebra ℝ G) (z : G) :
    pushWeight (f.coeff.support ×ˢ g.coeff.support) (productLaw (⇑f.coeff) (⇑g.coeff))
      (fun ω => ω.1 + ω.2) z = (f * g).coeff z := by sorry
