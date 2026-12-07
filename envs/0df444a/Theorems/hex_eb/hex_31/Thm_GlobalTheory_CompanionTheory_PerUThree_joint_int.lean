-- Prove2me | Theorems.hex_eb.hex_31.Thm_GlobalTheory_CompanionTheory_PerUThree_joint_int
-- name    : GlobalTheory.CompanionTheory.PerUThree.joint_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:42.113985+00:00
-- url     : https://prove2.me/theorems/eb31b23d-2213-5b25-9ebd-8f816aa65042
-- title:
--   Per UThree: joint int
-- statement:
--   The Per UThree construction uses the joint int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L243-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentThirdPart.lean#L243-L261

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_d3.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentThirdPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThree

theorem GlobalTheory.CompanionTheory.PerUThree.joint_int {Ψ : M23 → ℂ} {h : M22} {S : 𝓢(E2, ℂ)} (hS : ∀ y : E2, S y = gx Ψ h y.ofLp)
    {W : ℝ → ℂ} (hWm : Measurable W) {a : ℝ} (h1 : -1 < a) (h2 : a < 1)
    (hW : ∀ w, ‖W w‖ ≤ |w| ^ a) :
    Integrable (fun p : ℝ × ℝ => W p.2 * gx Ψ h ![p.1, p.2]) := by sorry
