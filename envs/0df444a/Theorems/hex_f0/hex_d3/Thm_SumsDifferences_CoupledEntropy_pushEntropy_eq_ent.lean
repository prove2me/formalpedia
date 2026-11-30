-- Prove2me | Theorems.hex_f0.hex_d3.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_ent
-- name    : SumsDifferences.CoupledEntropy.pushEntropy_eq_ent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:02:39.422319+00:00
-- url     : https://prove2.me/theorems/f0d37584-4706-4215-92b9-0c0363a978f6
-- title:
--   Coupled Entropy: push Entropy eq ent
-- statement:
--   A random variable whose law is `h` has entropy `ent h`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L97-L108
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L97-L108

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
omit [AddCommGroup G]

theorem SumsDifferences.CoupledEntropy.pushEntropy_eq_ent {ι : Type*} {Ω : Finset ι} {p : ι → ℝ} {F : ι → G}
    {h : AddMonoidAlgebra ℝ G} (hw : ∀ z, pushWeight Ω p F z = h.coeff z) :
    pushEntropy Ω p F = ent h := by sorry
