-- Prove2me | Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
-- name    : ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:27.439682+00:00
-- url     : https://prove2.me/theorems/f598d8fc-fe63-59f8-ab7d-42d7602573b8
-- title:
--   Odd: insert Gap Order Emb apply succ Above
-- statement:
--   The Odd construction uses the insert Gap Order Emb apply succ Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L256-L261
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L256-L261

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat))
    (j : Fin (k + 1)) :
    insertGapOrderEmb e i hgap ((gapSlot i).succAbove j) = e j := by sorry
