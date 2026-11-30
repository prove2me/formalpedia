-- Prove2me | Theorems.hex_e8.hex_2b.Thm_O3_stage9Execution_succ_current
-- name    : O3.stage9Execution_succ_current
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:43:19.345925+00:00
-- url     : https://prove2.me/theorems/e82b196a-71cc-552c-a4d9-7009c2a77f66
-- title:
--   O3: stage9 Execution succ current
-- statement:
--   The recurrence specialized to the non-user-supplied, source-exact theta
--   coefficients.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L125-L137
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L125-L137

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9Execution_succ_current {d : ℕ} (n : ℕ)
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) (i : ℕ) :
    (ogmgState (stage9ExecutionConfig n oracle M U) (i + 1)).current =
      ogmgV (stage9ExecutionConfig n oracle M U) i +
        (((stage9Theta n i - 1) * (2 * stage9Theta n (i + 1) - 1)) /
          (stage9Theta n i * (2 * stage9Theta n i - 1))) •
            (ogmgV (stage9ExecutionConfig n oracle M U) i -
              (ogmgState (stage9ExecutionConfig n oracle M U) i).previousV) +
        ((2 * stage9Theta n (i + 1) - 1) /
          (2 * stage9Theta n i - 1)) •
            (ogmgV (stage9ExecutionConfig n oracle M U) i -
              (ogmgState (stage9ExecutionConfig n oracle M U) i).current) := by sorry
