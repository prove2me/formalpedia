-- Prove2me | Theorems.hex_f7.hex_e9.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_curve_deriv
-- name    : GlobalTheory.CompanionTheory.WaveFc.Asm.curve_deriv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:22:40.451205+00:00
-- url     : https://prove2.me/theorems/f7e9f2b4-6a92-5d73-99c0-ff47cc1ce474
-- title:
--   Asm: curve deriv
-- statement:
--   The Asm construction uses the curve deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L265-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L265-L270

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {Ω : Msob μ V →ₗ[ℂ] Msob μ V} {T : Lp V 2 μ →L[ℂ] Lp V 2 μ}

theorem GlobalTheory.CompanionTheory.WaveFc.Asm.curve_deriv (hFc : Fcurve) (F : FCalc (Lp V 2 μ) (Msob μ V) Ω T) (c : ℝ) {N j : ℕ} (hj : j + 2 ≤ 4 * N) (t : ℝ)
    (x : Lp V 2 μ) :
    HasDerivAt (fun s => F.Φ (toC0 (wv c N j s)) x) (F.Φ (toC0 (wv c N (j + 1) t)) x) t := by sorry
