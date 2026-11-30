-- Prove2me | Theorems.hex_ed.hex_4b.Thm_ColomboGeneralK2_Odd_firstIndex_val
-- name    : ColomboGeneralK2.Odd.firstIndex_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:32:15.213959+00:00
-- url     : https://prove2.me/theorems/ed4b9e63-b7fd-5ba8-aa61-20d8b62c6dc2
-- title:
--   Odd: first Index val
-- statement:
--   The Odd construction uses the first Index val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L62-L63
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L62-L63

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section

theorem ColomboGeneralK2.Odd.firstIndex_val {m : Nat} (hm : 0 < m) :
    (firstIndex hm : Nat) = 0 := by sorry

attribute [defeq] ColomboGeneralK2.Odd.firstIndex_val
