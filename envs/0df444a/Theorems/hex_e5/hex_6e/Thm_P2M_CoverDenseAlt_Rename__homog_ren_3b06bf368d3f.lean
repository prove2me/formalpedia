-- Prove2me | Theorems.hex_e5.hex_6e.Thm_P2M_CoverDenseAlt_Rename__homog_ren_3b06bf368d3f
-- name    : P2M_CoverDenseAlt_Rename__homog_ren_3b06bf368d3f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:47:41.02175+00:00
-- url     : https://prove2.me/theorems/e56e3836-da6b-5752-b322-68bb20dbed4a
-- title:
--   P2 M Cover Dense Alt Rename  homog ren 3b06bf368d3f: P2 M Cover Dense Alt Rename  homog ren 3b06bf368d3f
-- statement:
--   The P2 M Cover Dense Alt Rename  homog ren 3b06bf368d3f construction uses the P2 M Cover Dense Alt Rename  homog ren 3b06bf368d3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L23-L34

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
omit [Fintype K]

theorem P2M_CoverDenseAlt_Rename__homog_ren_3b06bf368d3f {g : MRing ι} {a : K → ℕ} (hg : IsMultiHomog g a) : IsMultiHomog (ren e g) a := by sorry

alias «CoverDenseAlt».«Rename₂».«homog_ren» := P2M_CoverDenseAlt_Rename__homog_ren_3b06bf368d3f
