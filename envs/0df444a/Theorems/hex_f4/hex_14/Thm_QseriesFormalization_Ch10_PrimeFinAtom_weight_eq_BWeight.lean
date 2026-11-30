-- Prove2me | Theorems.hex_f4.hex_14.Thm_QseriesFormalization_Ch10_PrimeFinAtom_weight_eq_BWeight
-- name    : QseriesFormalization.Ch10.PrimeFinAtom.weight_eq_BWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:51:38.069877+00:00
-- url     : https://prove2.me/theorems/f41455c3-e520-524c-b23f-ae88eaeb66d7
-- title:
--   Prime Fin Atom: weight eq BWeight
-- statement:
--   The Prime Fin Atom construction uses the weight eq BWeight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L69-L93
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L69-L93

import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Mathlib.Tactic
import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PrimeFinAtom

theorem QseriesFormalization.Ch10.PrimeFinAtom.weight_eq_BWeight {N : Nat} (a : PrimeFinAtom N) :
    a.weight = BWeight a.kr.1 a.kr.2 := by sorry
