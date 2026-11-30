-- Prove2me | Theorems.hex_f1.hex_7f.Thm_ColomboGeneralK2_pairCol_delete_left
-- name    : ColomboGeneralK2.pairCol_delete_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:09.164192+00:00
-- url     : https://prove2.me/theorems/f17f0f12-b815-5263-af06-1237a7a007ed
-- title:
--   Colombo General K2: pair Col delete left
-- statement:
--   The Colombo General K2 construction uses the pair Col delete left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L136-L145
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L136-L145

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem ColomboGeneralK2.pairCol_delete_left {n : Nat} (h : Fin (n + 1))
    (q : Fin n) (side : Fin 2) :
    (pairCol (n + 1) h 0).succAbove
        ((reducedPairCol h).succAbove (pairCol n q side)) =
      pairCol (n + 1) (h.succAbove q) side := by sorry
