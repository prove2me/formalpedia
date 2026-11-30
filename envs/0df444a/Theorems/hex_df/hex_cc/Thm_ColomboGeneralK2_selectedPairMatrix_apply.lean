-- Prove2me | Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
-- name    : ColomboGeneralK2.selectedPairMatrix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:46.489505+00:00
-- url     : https://prove2.me/theorems/dfcc6295-ec06-56b9-a3d3-e3e50004c7cb
-- title:
--   Colombo General K2: selected Pair Matrix apply
-- statement:
--   The Colombo General K2 construction uses the selected Pair Matrix apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L58-L63
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L58-L63

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R]
omit [CommRing R]

theorem ColomboGeneralK2.selectedPairMatrix_apply {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (pairs : List.Vector I m) (row col : Fin (2 * m)) :
    selectedPairMatrix Z pairs row col =
      let qside := (pairColumnEquiv m).symm col
      Z (pairs.get qside.1) row qside.2 := by sorry

attribute [defeq] ColomboGeneralK2.selectedPairMatrix_apply
