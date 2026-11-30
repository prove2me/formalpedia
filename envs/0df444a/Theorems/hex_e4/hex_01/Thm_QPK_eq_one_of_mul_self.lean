-- Prove2me | Theorems.hex_e4.hex_01.Thm_QPK_eq_one_of_mul_self
-- name    : QPK.eq_one_of_mul_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:50:51.744478+00:00
-- url     : https://prove2.me/theorems/e401132c-edf5-59ff-a5bb-4a51eac86be1
-- title:
--   QPK: eq one of mul self
-- statement:
--   The QPK construction uses the eq one of mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilQuotientHaar/SiegelMeasureDefinition.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilQuotientHaar/SiegelMeasureDefinition.lean#L20-L28

import Mathlib
import Definitions.hex_c5.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientHaar_HaarMeasureUniqueness
import Definitions.hex_a1.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientHaar_SiegelMeasureDefinition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Topology Set
open scoped ENNReal Pointwise
open QPK
variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem QPK.eq_one_of_mul_self {c : ℝ≥0∞} (h : c * c = 1) : c = 1 := by sorry
