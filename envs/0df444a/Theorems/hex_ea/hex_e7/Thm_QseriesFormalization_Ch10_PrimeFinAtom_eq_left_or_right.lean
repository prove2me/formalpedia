-- Prove2me | Theorems.hex_ea.hex_e7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_eq_left_or_right
-- name    : QseriesFormalization.Ch10.PrimeFinAtom.eq_left_or_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:27:36.397131+00:00
-- url     : https://prove2.me/theorems/eae7c859-1e07-54bc-b57b-b1658bb45c5f
-- title:
--   Prime Fin Atom: eq left or right
-- statement:
--   The Prime Fin Atom construction uses the eq left or right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L48-L59
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L48-L59

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.PrimeFinAtom.eq_left_or_right
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (left : PrimeClassAtom x ((p - 1) / 10))
    (right : PrimeClassAtom (PhiInt.star x) ((p - 1) / 10))
    (a : PrimeFinAtom ((p - 1) / 10)) :
    a = left.atom ∨ a = right.atom := by sorry
