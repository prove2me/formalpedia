-- Prove2me | Theorems.hex_f3.hex_cf.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_lambda_eq_neg_iota
-- name    : QseriesFormalization.Ch10.OrientedSectorNormalization.lambda_eq_neg_iota
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:01:52.823706+00:00
-- url     : https://prove2.me/theorems/f3cf2101-c3fb-5e97-8c18-f0aaac29dabe
-- title:
--   Oriented Sector Normalization: lambda eq neg iota
-- statement:
--   The Oriented Sector Normalization construction uses the lambda eq neg iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L297-L313
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L297-L313

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.OrientedSectorNormalization.lambda_eq_neg_iota
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    {c : GeometricSectorCert x}
    (o : OrientedSectorNormalization (p := p) x c) :
    lambdaOf o.oriented = -iotaCert x c.toSectorCert := by sorry
