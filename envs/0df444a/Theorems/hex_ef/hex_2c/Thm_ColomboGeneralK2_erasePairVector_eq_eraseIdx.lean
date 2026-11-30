-- Prove2me | Theorems.hex_ef.hex_2c.Thm_ColomboGeneralK2_erasePairVector_eq_eraseIdx
-- name    : ColomboGeneralK2.erasePairVector_eq_eraseIdx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:45.116569+00:00
-- url     : https://prove2.me/theorems/ef2c59a7-0c15-5599-a8e4-1300d32ce633
-- title:
--   Colombo General K2: erase Pair Vector eq erase Idx
-- statement:
--   The Colombo General K2 construction uses the erase Pair Vector eq erase Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L65-L80
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L65-L80

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.erasePairVector_eq_eraseIdx {I : Type*} {n : Nat}
    (v : List.Vector I (n + 1)) (h : Fin (n + 1)) :
    erasePairVector v h = v.eraseIdx h := by sorry
