-- Prove2me | Theorems.hex_eb.hex_00.Thm_GlobalTheory_CompanionTheory_TubeFourier_inv_continuous_joint
-- name    : GlobalTheory.CompanionTheory.TubeFourier.inv_continuous_joint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T12:16:04.232649+00:00
-- url     : https://prove2.me/theorems/eb0015c0-c853-4969-bd7c-76e610365f8f
-- title:
--   Tube Fourier: inv continuous joint
-- statement:
--   The Tube Fourier construction uses the inv continuous joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseTransformContinuous.lean#L27-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseTransformContinuous.lean#L27-L82

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_ff.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussTubeOfTubeGood
import Definitions.hex_1e.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FInt
import Definitions.hex_ef.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseTransformContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology PositivityTheory.RgEis GlobalTheory.CompanionTheory.TubeFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TubeFourier

theorem GlobalTheory.CompanionTheory.TubeFourier.inv_continuous_joint : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (T : Type)
    [TopologicalSpace T] [FirstCountableTopology T] (φ : ℝ × ℝ → T → X), ExpDecay φ →
    Continuous (fun p : (ℝ × ℝ) × T => φ p.1 p.2) →
    Continuous (fun y : (ℂ × ℂ) × T => inv (fun t => φ t y.2) y.1) := by sorry
