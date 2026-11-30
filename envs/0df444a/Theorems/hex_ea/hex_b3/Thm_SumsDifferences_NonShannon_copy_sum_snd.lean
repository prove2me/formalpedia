-- Prove2me | Theorems.hex_ea.hex_b3.Thm_SumsDifferences_NonShannon_copy_sum_snd
-- name    : SumsDifferences.NonShannon.copy_sum_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:03:28.872515+00:00
-- url     : https://prove2.me/theorems/eab33425-f45f-4a2f-bb7d-7c313678ff22
-- title:
--   Non Shannon: copy sum snd
-- statement:
--   **Second marginal of the copy.**
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L95-L114
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L95-L114

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]

theorem SumsDifferences.NonShannon.copy_sum_snd {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    (φ : ι → ℝ) :
    ∑ q ∈ copySet s K, copyW s p K q * φ q.2 = ∑ i ∈ s, p i * φ i := by sorry
