-- Prove2me | Theorems.hex_f1.hex_99.Thm_GlobalTheory_T_exists_quotientMeasure_besselPeriodSubgroup_unitary
-- name    : GlobalTheory.T.exists_quotientMeasure_besselPeriodSubgroup_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:31:46.918917+00:00
-- url     : https://prove2.me/theorems/f199d2d6-a612-59be-8b32-ded4e9c59748
-- title:
--   T: exists quotient Measure bessel Period Subgroup unitary
-- statement:
--   The T construction uses the exists quotient Measure bessel Period Subgroup unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsQuotientMeasureBesselPeriodSubgroupUnitaryStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsQuotientMeasureBesselPeriodSubgroupUnitaryStatement.lean#L10-L11

import Mathlib
import Definitions.hex_09.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureBesselPeriodSubgroupUnitary
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureBesselPeriodSubgroupUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_quotientMeasure_besselPeriodSubgroup_unitary : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μW μN μG : Measure (Formalism.QuantumDeterminants.Mt k r)), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z → PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.UWset k r z) μW → PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μN → PI.BesselPeriodGGP.IsHaarOn (GG k r) μG → ∃ νq, PI.BesselPeriodGGP.IsQuotMeas μG (muSof μW μN) νq := by sorry
