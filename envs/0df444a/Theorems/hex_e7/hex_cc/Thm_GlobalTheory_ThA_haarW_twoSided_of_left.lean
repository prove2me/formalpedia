-- Prove2me | Theorems.hex_e7.hex_cc.Thm_GlobalTheory_ThA_haarW_twoSided_of_left
-- name    : GlobalTheory.ThA.haarW_twoSided_of_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:16:37.826954+00:00
-- url     : https://prove2.me/theorems/e7cce104-38f2-5109-8679-38848e603a23
-- title:
--   Th A: haar W two Sided of left
-- statement:
--   The Th A construction uses the haar W two Sided of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTwoSidedHaarOfLeftInvariantProbabilityCompact.lean#L57-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsTwoSidedHaarOfLeftInvariantProbabilityCompact.lean#L57-L92

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_5a.hex_56.Def_Formalism_HermitianCurvature_JcRadialModuleFormOfParts
import Definitions.hex_59.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTwoSidedHaarOfLeftInvariantProbabilityCompact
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

theorem GlobalTheory.ThA.haarW_twoSided_of_left : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μ : Measure (Mt k r)), inWb k r z → 0 < Tz k r z → Formalism.MainNotions.S.IsHaarOn (UWset k r z) μ → μ Set.univ = 1 → B.IsHaarOn (UWset k r z) μ := by sorry
