-- Prove2me | Theorems.hex_f1.hex_a0.Thm_O3_ogmgAllInterpolationGuardsHold_iff
-- name    : O3.ogmgAllInterpolationGuardsHold_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:59.593333+00:00
-- url     : https://prove2.me/theorems/f1a0a05a-2933-4d66-9a79-2941a30a3e27
-- title:
--   O3: ogmg All Interpolation Guards Hold iff
-- statement:
--   The O3 construction uses the ogmg All Interpolation Guards Hold iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L330-L342
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L330-L342

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgAllInterpolationGuardsHold_iff
    (cfg : OGMGExecutionConfig d) :
    OGMGAllInterpolationGuardsHold cfg ↔
      ∀ i j : Fin (cfg.horizon + 1),
        (ogmgInterpolationCheck cfg i j).Holds := by sorry
