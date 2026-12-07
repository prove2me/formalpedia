-- Prove2me | Theorems.hex_f4.hex_d0.Thm_GlobalTheory_ThA_measure_eq_smul_of_left_right
-- name    : GlobalTheory.ThA.measure_eq_smul_of_left_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:11:43.047053+00:00
-- url     : https://prove2.me/theorems/f4d077af-9112-5340-85d4-8b34cdcaf878
-- title:
--   Th A: measure eq smul of left right
-- statement:
--   The Th A construction uses the measure eq smul of left right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTwoSidedHaarOfLeftInvariantProbabilityCompact.lean#L31-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTwoSidedHaarOfLeftInvariantProbabilityCompact.lean#L31-L55

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_5a.hex_56.Def_Formalism_HermitianCurvature_JcRadialModuleFormOfParts
import Definitions.hex_59.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTwoSidedHaarOfLeftInvariantProbabilityCompact
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open scoped ENNReal
open GlobalTheory GlobalTheory.ThA

theorem GlobalTheory.ThA.measure_eq_smul_of_left_right {k r : ℕ} {U : Set (B.Mat k r)} {μ ν : Measure (Mt k r)}
    [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, (Matrix.of x : B.Mat k r) ∈ U) (hν : ∀ᵐ x ∂ν, (Matrix.of x : B.Mat k r) ∈ U)
    (hl : ∀ a ∈ U, Measure.map (lmulM a) μ = μ) (hr : ∀ a ∈ U, Measure.map (B.rmulF a) ν = ν) :
    ν = ν Set.univ • μ := by sorry
