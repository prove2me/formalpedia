-- Prove2me | Theorems.hex_f2.hex_a2.Thm_LateralTheory_E_UnderFAPf_fp_le
-- name    : LateralTheory.E.UnderFAPf.fp_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:31.231411+00:00
-- url     : https://prove2.me/theorems/f2a2e3d0-547b-512c-982d-8b456e74488c
-- title:
--   Under FAPf: fp le
-- statement:
--   The Under FAPf construction uses the fp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnderFAOf.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnderFAOf.lean#L25-L28

import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
import Definitions.hex_4a.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_UnderFAOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Cardinal
open LateralTheory LateralTheory.E LateralTheory.E.UnderFAPf
attribute [local instance] fact_isRegular_aleph0

theorem LateralTheory.E.UnderFAPf.fp_le (X : CommRingCat.{0}) : FP X ≤ isCardinalPresentable (Under X) (ℵ₀ : Cardinal.{0}) := by sorry
