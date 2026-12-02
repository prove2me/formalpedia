-- Prove2me | Theorems.hex_f6.hex_c8.Thm_PI_IwaMeasEx_KV_ofReal_mul_le
-- name    : PI.IwaMeasEx.KV.ofReal_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:13:23.621484+00:00
-- url     : https://prove2.me/theorems/f6c8db20-600e-58ae-95ab-b5edb7d91945
-- title:
--   KV: of Real mul le
-- statement:
--   The KV construction uses the of Real mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/IwasawaVolumeBoundOf.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/IwasawaVolumeBoundOf.lean#L95-L99

import Definitions.hex_2e.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicFundamentalDomain
import Definitions.hex_e7.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_IwasawaVolumeBoundOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.KV
open MeasureTheory
open scoped ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
  Formalism.L2.S.S7.PositiveOrthantChangeOfVariables
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)
open PI.IwaMeasEx.Sk

theorem PI.IwaMeasEx.KV.ofReal_mul_le (a b : ℝ) : ENNReal.ofReal a * ENNReal.ofReal b ≤ ENNReal.ofReal (a * b) := by sorry
