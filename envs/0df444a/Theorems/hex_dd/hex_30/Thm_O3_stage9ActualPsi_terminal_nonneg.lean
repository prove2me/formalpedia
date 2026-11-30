-- Prove2me | Theorems.hex_dd.hex_30.Thm_O3_stage9ActualPsi_terminal_nonneg
-- name    : O3.stage9ActualPsi_terminal_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:30:14.421378+00:00
-- url     : https://prove2.me/theorems/dd30f593-ba49-4522-87d1-7a530381d545
-- title:
--   O3: stage9 Actual Psi terminal nonneg
-- statement:
--   The terminal descent query and the proof-side lower bound imply
--   `psi_n ≥ 0` with the exact `1/(2M)` coefficient.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L100-L108
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L100-L108

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9ActualPsi_terminal_nonneg
    (cfg : OGMGExecutionConfig d) (fstar : ℝ) (hM : 0 < cfg.M)
    (hterminal : (ogmgTerminalDescentCheck cfg).Holds)
    (hlower : fstar ≤ (ogmgTerminalObservation cfg).value) :
    0 ≤ stage9ActualPsi cfg fstar cfg.horizon := by sorry
