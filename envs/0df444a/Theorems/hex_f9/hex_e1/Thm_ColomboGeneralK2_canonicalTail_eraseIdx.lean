-- Prove2me | Theorems.hex_f9.hex_e1.Thm_ColomboGeneralK2_canonicalTail_eraseIdx
-- name    : ColomboGeneralK2.canonicalTail_eraseIdx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:12.946727+00:00
-- url     : https://prove2.me/theorems/f9e17f64-adb9-56f3-b2c2-f7c0d0864278
-- title:
--   Colombo General K2: canonical Tail erase Idx
-- statement:
--   Erasing tail position `k` gives the canonical two-row-deletion
--   reindexing.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L119-L130
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L119-L130

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
set_option autoImplicit true
open ColomboGeneralK2
variable {R I J : Type*} [CommRing R]

theorem ColomboGeneralK2.canonicalTail_eraseIdx (n : Nat) (k : Fin (2 * n + 1)) :
    (List.ofFn (fun row : Fin (2 * n + 1) ↦
      (Fin.succ row : Fin (2 * (n + 1))))).eraseIdx k =
      List.ofFn (fun row : Fin (2 * n) ↦ Fin.succ (k.succAbove row)) := by sorry
