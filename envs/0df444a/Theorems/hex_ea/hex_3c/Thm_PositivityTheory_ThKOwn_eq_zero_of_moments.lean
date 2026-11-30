-- Prove2me | Theorems.hex_ea.hex_3c.Thm_PositivityTheory_ThKOwn_eq_zero_of_moments
-- name    : PositivityTheory.ThKOwn.eq_zero_of_moments
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:26:33.121126+00:00
-- url     : https://prove2.me/theorems/ea3cb1e0-df6b-5b9e-9f2c-011dbeef01f3
-- title:
--   Th KOwn: eq zero of moments
-- statement:
--   The Th KOwn construction uses the eq zero of moments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SchwartzMoments/EqZeroOfMoments.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SchwartzMoments/EqZeroOfMoments.lean#L14-L31

import Mathlib
import Definitions.hex_8f.hex_c2.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_MulLPowApply
import Definitions.hex_7f.hex_57.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_JetApply
import Definitions.hex_10.hex_db.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_DenseC
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
import Definitions.hex_c3.hex_37.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_EqZeroOfMoments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKOwn
open Filter Topology Complex PositivityTheory.ThKG.Loc.Bump
open scoped SchwartzMap ContDiff

theorem PositivityTheory.ThKOwn.eq_zero_of_moments {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {Q : X → ℂ} {w : ℝ} (hQ : Q.HasTemperateGrowth) (hw : 0 < w) (hre : ∀ x, (Q x).re ≤ -w * ‖x‖ ^ 2)
    {g : 𝓢(X, ℂ)} (hg : ∀ x, g x = cexp (Q x)) (T : 𝓢(X, ℂ) →L[ℂ] ℂ)
    (hT : ∀ (L : X →L[ℝ] ℝ) (m : ℕ), T ((mulL L ^ m) g) = 0) : T = 0 := by sorry
