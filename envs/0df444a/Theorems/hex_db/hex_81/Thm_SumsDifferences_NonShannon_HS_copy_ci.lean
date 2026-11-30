-- Prove2me | Theorems.hex_db.hex_81.Thm_SumsDifferences_NonShannon_HS_copy_ci
-- name    : SumsDifferences.NonShannon.HS_copy_ci
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:39:41.935831+00:00
-- url     : https://prove2.me/theorems/db811b81-f836-4f23-a52d-f92e9be731d8
-- title:
--   Non Shannon: HS copy ci
-- statement:
--   The Non Shannon construction uses the HS copy ci property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L179-L215
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L179-L215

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

theorem SumsDifferences.NonShannon.HS_copy_ci {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (v : Fin 5 → ι → G) :
    HS (copySet s (keyAB v)) (copyW s p (keyAB v)) (copyFam v) {0, 1, 2, 3, 4} + HS s p v {0, 1}
      = HS s p v {0, 1, 2, 3} + HS s p v {0, 1, 4} := by sorry
