-- Prove2me | Theorems.hex_f2.hex_b5.Thm_SumsDifferences_MultiScale_card_nsmul_sub_nsmul_mono
-- name    : SumsDifferences.MultiScale.card_nsmul_sub_nsmul_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:58:29.482982+00:00
-- url     : https://prove2.me/theorems/f2b5907a-3384-478e-8bbb-2861820b7f5e
-- title:
--   Multi Scale: card nsmul sub nsmul mono
-- statement:
--   Monotonicity of `|mB − nB|` in `m` and `n`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L30-L37
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L30-L37

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

theorem SumsDifferences.MultiScale.card_nsmul_sub_nsmul_mono {B : Finset G} (hB : B.Nonempty) {m n m' n' : ℕ}
    (hm : m ≤ m') (hn : n ≤ n') : #(m • B - n • B) ≤ #(m' • B - n' • B) := by sorry
