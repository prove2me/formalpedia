-- Prove2me | Theorems.hex_fb.hex_84.Thm_GlobalTheory_SgInf_IsomBound_sum_norm_mulVec_le
-- name    : GlobalTheory.SgInf.IsomBound.sum_norm_mulVec_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:52:23.232788+00:00
-- url     : https://prove2.me/theorems/fb84fb7c-8810-5938-84c5-c0b72cd6acc7
-- title:
--   Isom Bound: sum norm mul Vec le
-- statement:
--   The Isom Bound construction uses the sum norm mul Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L91-L99

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem GlobalTheory.SgInf.IsomBound.sum_norm_mulVec_le (Ti : Matrix ι ι ℂ) (y : ι → ℂ) (Y : ℝ) (hY : ∀ j, ‖y j‖ ≤ Y) :
    ∑ i, ‖(Ti *ᵥ y) i‖ ≤ (∑ i, ∑ j, ‖Ti i j‖) * Y := by sorry
