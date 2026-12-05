-- Prove2me | Theorems.hex_dc.hex_a9.Thm_P2M_ChowFormHeightComparison__CF_sum_normSq_eq_ba86e0885031
-- name    : P2M_ChowFormHeightComparison__CF_sum_normSq_eq_ba86e0885031
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:14:08.269391+00:00
-- url     : https://prove2.me/theorems/dca97c23-aea8-5c7b-94eb-09134534821a
-- title:
--   P2 M Chow Form Height Comparison  CF sum norm Sq eq ba86e0885031: P2 M Chow Form Height Comparison  CF sum norm Sq eq ba86e0885031
-- statement:
--   The P2 M Chow Form Height Comparison  CF sum norm Sq eq ba86e0885031 construction uses the P2 M Chow Form Height Comparison  CF sum norm Sq eq ba86e0885031 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SumNormSqUnitary.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SumNormSqUnitary.lean#L15-L18

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_fe.hex_9d.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfKnownTheorem
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_fa.hex_b6.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SumNormSqUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CxPts
open GroundTheory.Heights₂.Heights (HermNorm ArchData)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF

theorem P2M_ChowFormHeightComparison__CF_sum_normSq_eq_ba86e0885031 {m : ℕ} (w : Fin m → ℂ) : ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by sorry

alias «ChowFormHeightComparison₂».«CF».«sum_normSq_eq» := P2M_ChowFormHeightComparison__CF_sum_normSq_eq_ba86e0885031
