-- Prove2me | Theorems.hex_ea.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_log_oscMuNorm_line_0bf557804a98
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_log_oscMuNorm_line_0bf557804a98
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:54:21.689411+00:00
-- url     : https://prove2.me/theorems/eaac19f1-14e7-5fec-b41f-941c8a04e21d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density log osc Mu Norm line 0bf557804a98: P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density log osc Mu Norm line 0bf5
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density log osc Mu Norm line 0bf557804a98 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density log osc Mu Norm line 0bf557804a98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/POscLineDensity.lean#L56-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/POscLineDensity.lean#L56-L76

import Mathlib
import Definitions.hex_90.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscLineDensity
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_a8.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_POscLineDensity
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open InnerProductSpace Laplacian ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_log_oscMuNorm_line_0bf557804a98 (A B : Fin 2 → ℂ) {t : ℂ} (h0 : A 0 + B 0 * t ≠ 0) :
    Real.log (OscLine.oscMuNorm (fun p => A p.2 + B p.2 * t)) =
      OscLine.oscChartPot ((A 1 + B 1 * t) / (A 0 + B 0 * t)) - Real.log ‖A 0 + B 0 * t‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OscLineDensity».«log_oscMuNorm_line» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_log_oscMuNorm_line_0bf557804a98
