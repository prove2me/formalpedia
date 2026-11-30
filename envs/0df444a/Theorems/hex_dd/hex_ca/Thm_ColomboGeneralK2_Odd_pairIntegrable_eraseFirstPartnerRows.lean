-- Prove2me | Theorems.hex_dd.hex_ca.Thm_ColomboGeneralK2_Odd_pairIntegrable_eraseFirstPartnerRows
-- name    : ColomboGeneralK2.Odd.pairIntegrable_eraseFirstPartnerRows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:55.188399+00:00
-- url     : https://prove2.me/theorems/ddcaf0b0-c4a1-5f18-a7ba-668ae30d3734
-- title:
--   Odd: pair Integrable erase First Partner Rows
-- statement:
--   Deleting the two owner rows preserves the entrywise integrability
--   hypothesis needed by the recursive Pfaffian.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L35-L41
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnIntegral.lean#L35-L41

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem ColomboGeneralK2.Odd.pairIntegrable_eraseFirstPartnerRows {n : Nat}
    {Z : X → Fin (2 * (n + 1)) → Fin 2 → Real}
    (hZ : PairIntegrable mu Z) (k : Fin (2 * n + 1)) :
    PairIntegrable mu (eraseFirstPartnerRows Z k) := by sorry
