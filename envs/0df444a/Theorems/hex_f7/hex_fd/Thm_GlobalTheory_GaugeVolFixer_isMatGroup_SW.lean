-- Prove2me | Theorems.hex_f7.hex_fd.Thm_GlobalTheory_GaugeVolFixer_isMatGroup_SW
-- name    : GlobalTheory.GaugeVolFixer.isMatGroup_SW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:35.196632+00:00
-- url     : https://prove2.me/theorems/f7fdd265-e5e8-5009-9531-e104b772004f
-- title:
--   Gauge Vol Fixer: is Mat Group SW
-- statement:
--   The Gauge Vol Fixer construction uses the is Mat Group SW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupGaugeVolumeInHermitianUnitary.lean#L198-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupGaugeVolumeInHermitianUnitary.lean#L198-L225

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_ab.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbability
import Definitions.hex_96.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.GaugeVolFixer
open PI.RhsWLim PI.RhsWLim.W
variable {k r : ℕ}

theorem GlobalTheory.GaugeVolFixer.isMatGroup_SW : PI.IsMatGroup (SW k r) := by sorry
