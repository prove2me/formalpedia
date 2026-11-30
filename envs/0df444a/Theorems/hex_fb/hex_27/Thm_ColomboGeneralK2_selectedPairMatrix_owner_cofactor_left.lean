-- Prove2me | Theorems.hex_fb.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_left
-- name    : ColomboGeneralK2.selectedPairMatrix_owner_cofactor_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:09.16234+00:00
-- url     : https://prove2.me/theorems/fb2779d2-3e3a-579e-bb84-a52e07af8081
-- title:
--   Colombo General K2: selected Pair Matrix owner cofactor left
-- statement:
--   Deleting row zero, its partner, and the left/right columns of pair `h`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L159-L174
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L159-L174

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem ColomboGeneralK2.selectedPairMatrix_owner_cofactor_left {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I (n + 1)) (h : Fin (n + 1)) (k : Fin (2 * n + 1)) :
    ((selectedPairMatrix Z pairs).submatrix Fin.succ
        (pairCol (n + 1) h 0).succAbove).submatrix
          k.succAbove (reducedPairCol h).succAbove =
      selectedPairMatrix (eraseFirstPartnerRows Z k) (erasePairVector pairs h) := by sorry
