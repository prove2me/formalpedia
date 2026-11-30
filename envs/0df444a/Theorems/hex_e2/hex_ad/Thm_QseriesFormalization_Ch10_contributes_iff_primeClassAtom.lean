-- Prove2me | Theorems.hex_e2.hex_ad.Thm_QseriesFormalization_Ch10_contributes_iff_primeClassAtom
-- name    : QseriesFormalization.Ch10.contributes_iff_primeClassAtom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:36:58.688547+00:00
-- url     : https://prove2.me/theorems/e2ad947d-918b-5a08-a7ec-add303903998
-- title:
--   Ch10: contributes iff prime Class Atom
-- statement:
--   The Ch10 construction uses the contributes iff prime Class Atom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L164-L174
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L164-L174

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.contributes_iff_primeClassAtom
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c) :
    Contributes x c.toSectorCert ↔
      Nonempty (PrimeClassAtom x ((p - 1) / 10)) := by sorry
