-- Prove2me | Theorems.hex_f4.hex_74.Thm_SumsDifferences_NonShannon_HS_mono
-- name    : SumsDifferences.NonShannon.HS_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:23.474658+00:00
-- url     : https://prove2.me/theorems/f47425bb-61ea-4dcc-bde7-c0d7a9a34cc0
-- title:
--   Non Shannon: HS mono
-- statement:
--   The Non Shannon construction uses the HS mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L61-L65
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L61-L65

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]

theorem SumsDifferences.NonShannon.HS_mono {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (v : Fin n → ι → G) {S T : Finset (Fin n)} (h : S ⊆ T) : HS s p v S ≤ HS s p v T := by sorry
