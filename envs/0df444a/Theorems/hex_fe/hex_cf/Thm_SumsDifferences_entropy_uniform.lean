-- Prove2me | Theorems.hex_fe.hex_cf.Thm_SumsDifferences_entropy_uniform
-- name    : SumsDifferences.entropy_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:25:33.178526+00:00
-- url     : https://prove2.me/theorems/fecfe6b9-5474-4ced-8fb7-c161245650bc
-- title:
--   Sums Differences: entropy uniform
-- statement:
--   The entropy of the uniform law on a finite set.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L119-L125
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L119-L125

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}

theorem SumsDifferences.entropy_uniform (s : Finset ι) :
    entropy s (fun _ => (#s : ℝ)⁻¹) = Real.log #s := by sorry
