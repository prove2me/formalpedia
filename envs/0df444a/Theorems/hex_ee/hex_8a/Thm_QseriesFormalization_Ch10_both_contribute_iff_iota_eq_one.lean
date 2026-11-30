-- Prove2me | Theorems.hex_ee.hex_8a.Thm_QseriesFormalization_Ch10_both_contribute_iff_iota_eq_one
-- name    : QseriesFormalization.Ch10.both_contribute_iff_iota_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:14:56.718232+00:00
-- url     : https://prove2.me/theorems/ee8a991d-9173-5c87-bdd0-7ebadccb8571
-- title:
--   Ch10: both contribute iff iota eq one
-- statement:
--   The Ch10 construction uses the both contribute iff iota eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L34-L46
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L34-L46

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.both_contribute_iff_iota_eq_one
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x) :
    (Contributes x c.toSectorCert ∧
      Contributes (PhiInt.star x) c.reflected.toSectorCert) ↔
      iotaCert x c.toSectorCert = 1 := by sorry
