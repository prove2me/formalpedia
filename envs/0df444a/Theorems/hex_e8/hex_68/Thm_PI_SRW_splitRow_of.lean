-- Prove2me | Theorems.hex_e8.hex_68.Thm_PI_SRW_splitRow_of
-- name    : PI.SRW.splitRow_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:48:28.004852+00:00
-- url     : https://prove2.me/theorems/e8680820-031e-50e2-bdfd-f834bc199a0d
-- title:
--   SRW: split Row of
-- statement:
--   The SRW construction uses the split Row of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/SplitRowOf.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/SplitRowOf.lean#L11-L16

import Mathlib
import Definitions.hex_bd.hex_49.Def_Formalism_PeriodIntegrals_SplitRow
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_c4.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SplitRowOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.SRW.splitRow_of (hc : CoreStep) (ha : AaStep) (ht : TrStep) : PI.SplitRow.SplitRow := by sorry
