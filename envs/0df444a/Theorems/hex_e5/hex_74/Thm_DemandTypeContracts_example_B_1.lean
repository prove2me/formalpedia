-- Prove2me | Theorems.hex_e5.hex_74.Thm_DemandTypeContracts_example_B_1
-- name    : DemandTypeContracts.example_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:08.472489+00:00
-- url     : https://prove2.me/theorems/e5748568-f24f-5bb2-af39-826628261a9e
-- title:
--   Example B.1 — GSC+ is strictly broader than GSC
-- statement:
--   The explicit three-action function equal to zero on bundles of size at most one and one otherwise is GSC+ and is not GSC.
--
--   Differences from the source: none.
-- source:
--   arXiv:2604.15125v1, Example B.1, p. 26

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Example B.1, p. 26. -/
theorem example_B_1 :
    let f : Valuation 3 := fun S => if S.card ≤ 1 then 0 else 1
    IsGSCPlus f ∧ ¬ IsGSC f := by sorry

end DemandTypeContracts
