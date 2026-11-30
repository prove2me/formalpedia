-- Prove2me | Theorems.hex_e4.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_hessC_congr_germ_821fef4967c6
-- name    : P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_hessC_congr_germ_821fef4967c6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:20.481046+00:00
-- url     : https://prove2.me/theorems/e47ef080-4a6e-5547-bb41-31d2cd4e7894
-- title:
--   P2 M Ground Theory Heights  Heights Segre Chart Sheet Comparison hess C congr germ 821fef4967c6: P2 M Ground Theory Heights  Heights Segre Chart Sheet Comparison hess C congr germ 821fef4967c6
-- statement:
--   The P2 M Ground Theory Heights  Heights Segre Chart Sheet Comparison hess C congr germ 821fef4967c6 construction uses the P2 M Ground Theory Heights  Heights Segre Chart Sheet Comparison hess C congr germ 821fef4967c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreChartSheetCompare.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PSegreChartSheetCompare.lean#L16-L19

import Mathlib
import Definitions.hex_3c.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartSheetCompare
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Definitions.hex_13.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartSheetCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm pot segre)
open ComplexSets Matrix Filter Topology
open GroundTheory.Heights₂.Heights.SegreChartSheetComparison

theorem P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_hessC_congr_germ_821fef4967c6 {D : ℕ} {f g : (Fin D → ℂ) → ℝ} {y : Fin D → ℂ} (h : f =ᶠ[𝓝 y] g) :
    ReciprocityTheory.AnForm.hessC f y = ReciprocityTheory.AnForm.hessC g y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SegreChartSheetComparison».«hessC_congr_germ» := P2M_GroundTheory_Heights__Heights_SegreChartSheetComparison_hessC_congr_germ_821fef4967c6
