-- Prove2me | Theorems.hex_fd.hex_86.Thm_QseriesFormalization_Ch10_both_good_atom_coordinates
-- name    : QseriesFormalization.Ch10.both_good_atom_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:33:33.484608+00:00
-- url     : https://prove2.me/theorems/fd861a6a-0806-4204-a741-f649881ad69d
-- title:
--   Ch10: both good atom coordinates
-- statement:
--   The Ch10 construction uses the both good atom coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeSignCoherence.lean#L24-L118
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeSignCoherence.lean#L24-L118

import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Mathlib.Tactic
import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.both_good_atom_coordinates
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (hleft : Contributes x c.toSectorCert)
    (hright : Contributes (PhiInt.star x) c.reflected.toSectorCert)
    (left : PrimeClassAtom x ((p - 1) / 10))
    (right : PrimeClassAtom (PhiInt.star x) ((p - 1) / 10)) :
    ∃ k t : Int,
      left.atom.kr = (k, 2 * t) ∧
        right.atom.kr = (t, 2 * k) := by sorry
