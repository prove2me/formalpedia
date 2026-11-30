-- Prove2me | Theorems.hex_fa.hex_88.Thm_GlobalTheory_JR_UnitsHaar_unitsMeas_eq
-- name    : GlobalTheory.JR.UnitsHaar.unitsMeas_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:10:43.299207+00:00
-- url     : https://prove2.me/theorems/fa882e39-ce1d-522a-a611-259238e8501a
-- title:
--   Units Haar: units Meas eq
-- statement:
--   The Units Haar construction uses the units Meas eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleUnitsHaarMeasureDivAbsIsHaarMeasure.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleUnitsHaarMeasureDivAbsIsHaarMeasure.lean#L63-L68

import Mathlib
import Definitions.hex_8b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LeftMulTau
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_7d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleUnitsHaarMeasureDivAbsIsHaarMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitsHaar
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
  [Unram F E] (A : Et F E)
omit [Unram F E]

theorem GlobalTheory.JR.UnitsHaar.unitsMeas_eq (μK : Measure A.K) :
    LinDesc.unitsMeas A μK = (μK.withDensity fun t => (dens A t : ℝ≥0∞)).comap Units.val := by sorry
