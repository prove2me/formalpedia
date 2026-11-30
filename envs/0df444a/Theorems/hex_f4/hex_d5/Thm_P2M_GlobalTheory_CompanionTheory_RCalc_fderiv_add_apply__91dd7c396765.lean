-- Prove2me | Theorems.hex_f4.hex_d5.Thm_P2M_GlobalTheory_CompanionTheory_RCalc_fderiv_add_apply__91dd7c396765
-- name    : P2M_GlobalTheory_CompanionTheory_RCalc_fderiv_add_apply__91dd7c396765
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:59.342943+00:00
-- url     : https://prove2.me/theorems/f4d5aab2-51ae-5fc8-b6f5-3e5a5857ebaf
-- title:
--   P2 M Global Theory Companion Theory RCalc fderiv add apply  91dd7c396765: P2 M Global Theory Companion Theory RCalc fderiv add apply  91dd7c396765
-- statement:
--   The P2 M Global Theory Companion Theory RCalc fderiv add apply  91dd7c396765 construction uses the P2 M Global Theory Companion Theory RCalc fderiv add apply  91dd7c396765 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableAtOfSmooth.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableAtOfSmooth.lean#L43-L45

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem P2M_GlobalTheory_CompanionTheory_RCalc_fderiv_add_apply__91dd7c396765 {f h : E → F} {g : E} (hf : DifferentiableAt ℝ f g) (hh : DifferentiableAt ℝ h g) (v : E) :
    fderiv ℝ (f + h) g v = fderiv ℝ f g v + fderiv ℝ h g v := by sorry

alias «GlobalTheory».«CompanionTheory».«RCalc».«fderiv_add_apply'» := P2M_GlobalTheory_CompanionTheory_RCalc_fderiv_add_apply__91dd7c396765
