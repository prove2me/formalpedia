-- Prove2me | Theorems.hex_f1.hex_4b.Thm_P2M_CoverDenseAlt_Rename__divSupp_map_5fa651071070
-- name    : P2M_CoverDenseAlt_Rename__divSupp_map_5fa651071070
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:34:22.357015+00:00
-- url     : https://prove2.me/theorems/f14b8ddd-f5de-5d8d-85ea-6cbbdc746c64
-- title:
--   P2 M Cover Dense Alt Rename  div Supp map 5fa651071070: P2 M Cover Dense Alt Rename  div Supp map 5fa651071070
-- statement:
--   The P2 M Cover Dense Alt Rename  div Supp map 5fa651071070 construction uses the P2 M Cover Dense Alt Rename  div Supp map 5fa651071070 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean#L73-L81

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
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]

theorem P2M_CoverDenseAlt_Rename__divSupp_map_5fa651071070 (V : Ideal (MRing ι)) (s : MRing ι) :
    divSupp (V.map (ren e)) (ren e s) = Ideal.map (ren e) '' divSupp V s := by sorry

alias «CoverDenseAlt».«Rename₂».«divSupp_map» := P2M_CoverDenseAlt_Rename__divSupp_map_5fa651071070
