-- Prove2me | Theorems.hex_ef.hex_40.Thm_PositivityTheory_ThKF0_RealL_test_lag
-- name    : PositivityTheory.ThKF0.RealL.test_lag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:50.014846+00:00
-- url     : https://prove2.me/theorems/ef408917-0832-539c-aaee-223b26270a26
-- title:
--   Real L: test lag
-- statement:
--   The Real L construction uses the test lag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/HasDerivAtEc.lean#L191-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/LagrangianUniqueness/HasDerivAtEc.lean#L191-L208

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.RealL
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem PositivityTheory.ThKF0.RealL.test_lag (P : Submodule ℝ E) (b : E →ₗ[ℝ] E) (hb : ∀ x y, ⟪x, b y⟫ = ⟪y, b x⟫) :
    Test {w : E × E | ∃ p ∈ P, ∃ q ∈ Pᗮ, w = (p, b p + q)} := by sorry
