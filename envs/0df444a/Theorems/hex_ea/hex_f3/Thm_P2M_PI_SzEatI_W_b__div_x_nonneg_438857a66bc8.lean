-- Prove2me | Theorems.hex_ea.hex_f3.Thm_P2M_PI_SzEatI_W_b__div_x_nonneg_438857a66bc8
-- name    : P2M_PI_SzEatI_W_b__div_x_nonneg_438857a66bc8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:43:48.562502+00:00
-- url     : https://prove2.me/theorems/eaf3eafe-4ba6-4f3e-95b6-9e9ba5f44bfa
-- title:
--   P2 M PI Sz Eat I W b  div x nonneg 438857a66bc8: P2 M PI Sz Eat I W b  div x nonneg 438857a66bc8
-- statement:
--   The P2 M PI Sz Eat I W b  div x nonneg 438857a66bc8 construction uses the P2 M PI Sz Eat I W b  div x nonneg 438857a66bc8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/BDivXNonneg.lean#L39-L39

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} (L : SizeData₂ D)

theorem P2M_PI_SzEatI_W_b__div_x_nonneg_438857a66bc8 : 0 ≤ L.sc.b' / L.sc.x := by sorry

alias «PI».«SzEatI».«W».«b'_div_x_nonneg» := P2M_PI_SzEatI_W_b__div_x_nonneg_438857a66bc8
