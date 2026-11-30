-- Prove2me | Theorems.hex_ed.hex_c5.Thm_O3_sqrt_four_condition_le
-- name    : O3.sqrt_four_condition_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:52.882349+00:00
-- url     : https://prove2.me/theorems/edc5444b-b32d-5ddb-bb39-8b4923efa400
-- title:
--   O3: sqrt four condition le
-- statement:
--   The O3 construction uses the sqrt four condition le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L44-L48
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L44-L48

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.sqrt_four_condition_le (P : AdmissibleInstance d p) :
    Real.sqrt (4 * P.condition) ≤ 2 * Real.sqrt P.conditionBar := by sorry
