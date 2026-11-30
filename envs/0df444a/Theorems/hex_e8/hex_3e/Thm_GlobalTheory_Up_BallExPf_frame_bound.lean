-- Prove2me | Theorems.hex_e8.hex_3e.Thm_GlobalTheory_Up_BallExPf_frame_bound
-- name    : GlobalTheory.Up.BallExPf.frame_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:55.438119+00:00
-- url     : https://prove2.me/theorems/e83ef192-c861-589e-81e3-da1cdce27fe5
-- title:
--   Ball Ex Pf: frame bound
-- statement:
--   The Ball Ex Pf construction uses the frame bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/OneAddLeLminorSq.lean#L237-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/OneAddLeLminorSq.lean#L237-L257

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_d7.hex_ae.Def_ReciprocityTheory_SemistableReduction_ShareBall
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.BallExPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.Up.BallExPf.frame_bound (hr : 0 < r) (X : Data E r) {x0 x1 : Frame X.Ψ r} (h0 : IsOrth X x0)
    (h1 : IsOrth X x1) (hρ : rhX X x0 x1 < 1 / (49 * (r : ℝ) ^ 2)) (τ : X.Ψ) (u : Fin r → ℂ) :
    ReciprocityTheory.MultiplicativeHeights.normSq (((mat x0 τ)⁻¹ * mat x1 τ)⁻¹ *ᵥ u) ≤
        ReciprocityTheory.MultiplicativeHeights.ballRatio r * ReciprocityTheory.MultiplicativeHeights.normSq u ∧
      ReciprocityTheory.MultiplicativeHeights.normSq (((mat x0 τ)⁻¹ * mat x1 τ) *ᵥ u) ≤
        ReciprocityTheory.MultiplicativeHeights.ballRatio r * ReciprocityTheory.MultiplicativeHeights.normSq u := by sorry
