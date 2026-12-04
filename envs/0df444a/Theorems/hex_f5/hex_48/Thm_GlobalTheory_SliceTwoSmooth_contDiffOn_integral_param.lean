-- Prove2me | Theorems.hex_f5.hex_48.Thm_GlobalTheory_SliceTwoSmooth_contDiffOn_integral_param
-- name    : GlobalTheory.SliceTwoSmooth.contDiffOn_integral_param
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:32:25.168277+00:00
-- url     : https://prove2.me/theorems/f5485c75-6e6e-5245-969e-d7d4ff6be40f
-- title:
--   Slice Two Smooth: cont Diff On integral param
-- statement:
--   The Slice Two Smooth construction uses the cont Diff On integral param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L70-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L70-L103

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.SliceTwoSmooth
open Topology Filter
open scoped ContDiff
variable {X P : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem GlobalTheory.SliceTwoSmooth.contDiffOn_integral_param (ν : Measure X) [IsFiniteMeasure ν] {U : Set P} (hU : IsOpen U) {S : Set X}
    (hS : IsCompact S) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (H : X → P → F),
      (∀ u, ∃ v ∈ S, H u = H v) → (∀ u, ContDiffOn ℝ ∞ (H u) U) →
      (∀ m : ℕ, ContinuousOn (fun p : X × P => iteratedFDeriv ℝ m (H p.1) p.2) (Set.univ ×ˢ U)) →
      ContDiffOn ℝ n (fun x => ∫ u, H u x ∂ν) U := by sorry
