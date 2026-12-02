-- Prove2me | Theorems.hex_f6.hex_f2.Thm_LateralTheory_E_IntClosPf_IntClos_of
-- name    : LateralTheory.E.IntClosPf.IntClos_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:41:52.778964+00:00
-- url     : https://prove2.me/theorems/f6f2f765-e507-54c9-bb38-e0f08821781a
-- title:
--   Int Clos Pf: Int Clos of
-- statement:
--   The Int Clos Pf construction uses the Int Clos of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntClosPf.lean#L38-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntClosPf.lean#L38-L70

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_ee.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_IntClosPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.IntClosPf

theorem LateralTheory.E.IntClosPf.IntClos_of (hH : HensInt) : IntClos := by sorry
