-- Prove2me | Theorems.hex_e4.hex_4c.Thm_ColomboGeneralK2_finsetADMSRhs_marked_recurrence
-- name    : ColomboGeneralK2.finsetADMSRhs_marked_recurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:58.360133+00:00
-- url     : https://prove2.me/theorems/e44ce1af-f416-5f56-a429-10f1bb4d7819
-- title:
--   Colombo General K2: finset ADMSRhs marked recurrence
-- statement:
--   The Colombo General K2 construction uses the finset ADMSRhs marked recurrence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L289-L318
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L289-L318

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]

theorem ColomboGeneralK2.finsetADMSRhs_marked_recurrence {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (w : I → R) (U : Finset I) :
    finsetADMSRhs (n + 1) Z w U =
      ∑ t ∈ U, ∑ rest ∈ (U.erase t).powersetCard n,
        w t * (∏ r ∈ rest, w r) *
          (∑ k : Fin (2 * n + 1),
            (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
              selectedPairDetFinset (eraseFirstPartnerRows Z k) rest) := by sorry
