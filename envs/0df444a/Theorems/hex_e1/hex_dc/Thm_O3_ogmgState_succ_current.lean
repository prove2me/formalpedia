-- Prove2me | Theorems.hex_e1.hex_dc.Thm_O3_ogmgState_succ_current
-- name    : O3.ogmgState_succ_current
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:03.68682+00:00
-- url     : https://prove2.me/theorems/e1dce6d8-4702-408e-a056-7d40104a735b
-- title:
--   O3: ogmg State succ current
-- statement:
--   The actual source recurrence with its coefficients unchanged.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L113-L121
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L113-L121

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgState_succ_current (cfg : OGMGExecutionConfig d) (i : ℕ) :
    (ogmgState cfg (i + 1)).current =
      ogmgV cfg i +
        (((cfg.theta i - 1) * (2 * cfg.theta (i + 1) - 1)) /
          (cfg.theta i * (2 * cfg.theta i - 1))) •
            (ogmgV cfg i - (ogmgState cfg i).previousV) +
        ((2 * cfg.theta (i + 1) - 1) / (2 * cfg.theta i - 1)) •
          (ogmgV cfg i - (ogmgState cfg i).current) := by sorry
