-- Prove2me | Theorems.hex_e9.hex_c3.Thm_SumsDifferences_condEntropy_le
-- name    : SumsDifferences.condEntropy_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:32.417107+00:00
-- url     : https://prove2.me/theorems/e9c31bb5-dcc4-5e1d-82a3-3135041de5d5
-- title:
--   Sums Differences: cond Entropy le
-- statement:
--   Conditioning reduces entropy: `H(f | g) ≤ H(f)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L297-L302
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L297-L302

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem SumsDifferences.condEntropy_le {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (f : ι → α) (g : ι → β) :
    condEntropy s p f g ≤ pushEntropy s p f := by sorry
