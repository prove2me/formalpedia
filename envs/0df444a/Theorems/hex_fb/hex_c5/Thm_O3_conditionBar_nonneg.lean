-- Prove2me | Theorems.hex_fb.hex_c5.Thm_O3_conditionBar_nonneg
-- name    : O3.conditionBar_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:02.61108+00:00
-- url     : https://prove2.me/theorems/fbc51602-f02b-5192-a27c-d305e55e2aae
-- title:
--   O3: condition Bar nonneg
-- statement:
--   The O3 construction uses the condition Bar nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L21-L22
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L21-L22

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.conditionBar_nonneg (P : AdmissibleInstance d p) :
    0 ≤ P.conditionBar := by sorry
