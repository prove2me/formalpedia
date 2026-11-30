-- Prove2me | Theorems.hex_f6.hex_67.Thm_GlobalTheory_CompanionTheory_GelLevi_fderiv_of_line
-- name    : GlobalTheory.CompanionTheory.GelLevi.fderiv_of_line
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:31:55.309497+00:00
-- url     : https://prove2.me/theorems/f6678a26-ade3-5340-b2dd-850ec46b6655
-- title:
--   Gel Levi: fderiv of line
-- statement:
--   The Gel Levi construction uses the fderiv of line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L226-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L226-L230

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem GlobalTheory.CompanionTheory.GelLevi.fderiv_of_line {x : E → F} {g : E} (hd : DifferentiableAt ℝ x g) (v : E)
    (e : ∀ᶠ t : ℝ in nhds 0, x (g + t • v) = x g) : fderiv ℝ x g v = 0 := by sorry
