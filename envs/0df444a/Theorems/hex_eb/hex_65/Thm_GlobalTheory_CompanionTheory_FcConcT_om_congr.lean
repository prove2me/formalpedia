-- Prove2me | Theorems.hex_eb.hex_65.Thm_GlobalTheory_CompanionTheory_FcConcT_om_congr
-- name    : GlobalTheory.CompanionTheory.FcConcT.om_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:55:16.711108+00:00
-- url     : https://prove2.me/theorems/eb659243-7a2e-5347-83ec-13280e923fc1
-- title:
--   Fc Conc T: om congr
-- statement:
--   The Fc Conc T construction uses the om congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L115-L121

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
omit [MeasurableSpace (G n)] [BorelSpace (G n)]

theorem GlobalTheory.CompanionTheory.FcConcT.om_congr (hOm : OmFormula) {f f' : Mat n → V} (hc : ContDiffOn ℝ ∞ f (GLs n))
    (hc' : ContDiffOn ℝ ∞ f' (GLs n)) (h : ∀ g ∈ GLs n, f g = f' g) :
    ∀ g ∈ GLs n, Om f g = Om f' g := by sorry
