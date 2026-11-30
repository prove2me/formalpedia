-- Prove2me | Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
-- name    : ColomboGeneralK2.erasePairVector_get
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:49.028335+00:00
-- url     : https://prove2.me/theorems/f9141a06-ad83-4c98-b4d4-7adc26b135ba
-- title:
--   Colombo General K2: erase Pair Vector get
-- statement:
--   The Colombo General K2 construction uses the erase Pair Vector get property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L125-L128
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L125-L128

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem ColomboGeneralK2.erasePairVector_get {n : Nat} (pairs : List.Vector I (n + 1))
    (h : Fin (n + 1)) (q : Fin n) :
    (erasePairVector pairs h).get q = pairs.get (h.succAbove q) := by sorry
