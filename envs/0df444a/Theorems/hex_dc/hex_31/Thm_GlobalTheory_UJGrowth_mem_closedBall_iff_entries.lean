-- Prove2me | Theorems.hex_dc.hex_31.Thm_GlobalTheory_UJGrowth_mem_closedBall_iff_entries
-- name    : GlobalTheory.UJGrowth.mem_closedBall_iff_entries
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:17:34.387603+00:00
-- url     : https://prove2.me/theorems/dc318180-1c56-5ca4-b34c-22b66cb83ec1
-- title:
--   UJGrowth: mem closed Ball iff entries
-- statement:
--   The UJGrowth construction uses the mem closed Ball iff entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJHaarEntryBoundedPolynomialGrowth.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJHaarEntryBoundedPolynomialGrowth.lean#L20-L23

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJHaarEntryBoundedPolynomialGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open scoped Matrix
open GlobalTheory GlobalTheory.UJGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.UJGrowth.mem_closedBall_iff_entries {x y : Fin n → Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R) :
    x ∈ closedBall y R ↔ ∀ i j, ‖x i j - y i j‖ ≤ R := by sorry
