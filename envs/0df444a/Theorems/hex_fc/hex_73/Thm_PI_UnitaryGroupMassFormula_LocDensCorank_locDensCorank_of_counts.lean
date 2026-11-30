-- Prove2me | Theorems.hex_fc.hex_73.Thm_PI_UnitaryGroupMassFormula_LocDensCorank_locDensCorank_of_counts
-- name    : PI.UnitaryGroupMassFormula.LocDensCorank.locDensCorank_of_counts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:38.162136+00:00
-- url     : https://prove2.me/theorems/fc732ca5-26d4-52b7-b6a0-ff8e1f17960c
-- title:
--   Loc Dens Corank: loc Dens Corank of counts
-- statement:
--   The Loc Dens Corank construction uses the loc Dens Corank of counts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/LocDensCorankOfCounts.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalDensityCorank/LocDensCorankOfCounts.lean#L23-L24

import Mathlib
import Definitions.hex_f2.hex_19.Def_Formalism_PeriodIntegrals_LocDensCorank
import Definitions.hex_24.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_SplitCount
import Definitions.hex_b3.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EulerFactorTwo
import Definitions.hex_49.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_CongruenceDensity
import Definitions.hex_0c.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_LocDensCorankOfCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocDensCorank

theorem PI.UnitaryGroupMassFormula.LocDensCorank.locDensCorank_of_counts (hF : FieldCount) (hS : SplitCount) : PI.LocDensCorank.LocDensCorank := by sorry
