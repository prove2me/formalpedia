-- Prove2me | Theorems.hex_e2.hex_ad.Thm_GlobalTheory_CompanionTheory_FuncCalc_lift_norm_le
-- name    : GlobalTheory.CompanionTheory.FuncCalc.lift_norm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:58:39.576864+00:00
-- url     : https://prove2.me/theorems/e2ad364d-9a0c-5a42-a532-7c4a406b11f1
-- title:
--   Func Calc: lift norm le
-- statement:
--   The Func Calc construction uses the lift norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteFourierCoefficients.lean#L304-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteFourierCoefficients.lean#L304-L309

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteFourierCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ZeroAtInfty InnerProductSpace ComplexConjugate
open Complex Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FuncCalc
variable {A : Type*} [CStarAlgebra A]

theorem GlobalTheory.CompanionTheory.FuncCalc.lift_norm_le (g : C₀(ℝ, ℂ)) (z : ℂ) : ‖lift g z‖ ≤ ‖g‖ := by sorry
