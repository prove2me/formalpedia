-- Prove2me | Theorems.hex_e9.hex_d3.Thm_SumsDifferences_NonShannon_HS_copy_fst
-- name    : SumsDifferences.NonShannon.HS_copy_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:38:30.343549+00:00
-- url     : https://prove2.me/theorems/e9d3d226-cd44-5111-a6d9-d7162de394e9
-- title:
--   Non Shannon: HS copy fst
-- statement:
--   The Non Shannon construction uses the HS copy fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L144-L157
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L144-L157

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

theorem SumsDifferences.NonShannon.HS_copy_fst {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (v : Fin 5 → ι → G)
    {S : Finset (Fin 5)} (h4 : (4 : Fin 5) ∉ S) :
    HS (copySet s (keyAB v)) (copyW s p (keyAB v)) (copyFam v) S = HS s p v S := by sorry
