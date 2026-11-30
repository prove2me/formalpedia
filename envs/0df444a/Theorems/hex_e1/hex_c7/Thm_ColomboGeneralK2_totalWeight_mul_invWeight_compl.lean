-- Prove2me | Theorems.hex_e1.hex_c7.Thm_ColomboGeneralK2_totalWeight_mul_invWeight_compl
-- name    : ColomboGeneralK2.totalWeight_mul_invWeight_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:23.254723+00:00
-- url     : https://prove2.me/theorems/e1c79a15-3f70-576f-8f19-29d9fd22e44f
-- title:
--   Colombo General K2: total Weight mul inv Weight compl
-- statement:
--   The Colombo General K2 construction uses the total Weight mul inv Weight compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/P4Complement.lean#L50-L58
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/P4Complement.lean#L50-L58

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
set_option autoImplicit true
open ColomboGeneralK2
variable {K : Type*} [Field K]

theorem ColomboGeneralK2.totalWeight_mul_invWeight_compl {m : Nat}
    (w : Fin (m + 2) → K) (hw : ∀ t, w t ≠ 0)
    (S : Finset (Fin (m + 2))) :
    (∏ t, w t) * (∏ t ∈ Sᶜ, (w t)⁻¹) = ∏ t ∈ S, w t := by sorry
