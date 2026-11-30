-- Prove2me | Theorems.hex_e4.hex_40.Thm_GlobalTheory_GaugeVolFixer_iM_memb
-- name    : GlobalTheory.GaugeVolFixer.iM_memb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:57:45.833346+00:00
-- url     : https://prove2.me/theorems/e440751c-8397-5df6-8013-24c82d80de3b
-- title:
--   Gauge Vol Fixer: i M memb
-- statement:
--   The Gauge Vol Fixer construction uses the i M memb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupGaugeVolumeInHermitianUnitary.lean#L587-L589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupGaugeVolumeInHermitianUnitary.lean#L587-L589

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

theorem GlobalTheory.GaugeVolFixer.iM_memb : MeasurableEmbedding (iM k r) := by sorry
