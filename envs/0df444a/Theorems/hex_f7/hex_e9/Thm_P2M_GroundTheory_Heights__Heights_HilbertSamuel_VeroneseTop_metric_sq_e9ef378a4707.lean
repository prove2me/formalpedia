-- Prove2me | Theorems.hex_f7.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_sq_e9ef378a4707
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_sq_e9ef378a4707
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:55.598152+00:00
-- url     : https://prove2.me/theorems/f7e94008-073e-4b9c-a243-aef63667fc13
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top metric sq e9ef378a4707: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top metric sq e9ef378a4707
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top metric sq e9ef378a4707 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top metric sq e9ef378a4707 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseTop.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseTop.lean#L72-L79

import Mathlib
import Definitions.hex_fe.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseGraph
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_53.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIMultilin
import Definitions.hex_3f.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseTop

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_sq_e9ef378a4707 (D : ℕ) (u : Ix (Veronese.Idx D) → ℂ) :
    (Veronese.metric D).ρ u ^ 2 = ∑ q, Veronese.wt q * ‖u q‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseTop».«metric_sq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_metric_sq_e9ef378a4707
