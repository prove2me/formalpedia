-- Prove2me | Theorems.hex_ed.hex_2c.Thm_O3_stage9Execution_velocity_p_relation
-- name    : O3.stage9Execution_velocity_p_relation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:36.870008+00:00
-- url     : https://prove2.me/theorems/ed2cb744-6749-4c66-8820-e6324613bf0c
-- title:
--   O3: stage9 Execution velocity p relation
-- statement:
--   Source-exact specialization of the velocity identity.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L215-L225
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L215-L225

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9Execution_velocity_p_relation {d : ℕ} (n : ℕ)
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) (hM : M ≠ 0) (i : ℕ) :
    let cfg := stage9ExecutionConfig n oracle M U
    M • (ogmgV cfg i - (ogmgState cfg i).previousV) =
      (-stage9Theta n i) •
        (stage9P (stage9Theta n) (ogmgGradient cfg) i +
          stage9P (stage9Theta n) (ogmgGradient cfg) (i + 1)) := by sorry
