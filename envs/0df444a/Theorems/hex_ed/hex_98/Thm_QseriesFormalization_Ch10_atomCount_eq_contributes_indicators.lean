-- Prove2me | Theorems.hex_ed.hex_98.Thm_QseriesFormalization_Ch10_atomCount_eq_contributes_indicators
-- name    : QseriesFormalization.Ch10.atomCount_eq_contributes_indicators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:15:32.170132+00:00
-- url     : https://prove2.me/theorems/ed981fd3-1b4a-51a1-af59-67c423c1a855
-- title:
--   Ch10: atom Count eq contributes indicators
-- statement:
--   Exact finite count as the sum of the two geometric contribution
--   indicators.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L96-L163
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean#L96-L163

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.atomCount_eq_contributes_indicators
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected) :
    atomCount ((p - 1) / 10) =
      (if Contributes x c.toSectorCert then 1 else 0) +
      (if Contributes (PhiInt.star x) c.reflected.toSectorCert then 1 else 0) := by sorry
