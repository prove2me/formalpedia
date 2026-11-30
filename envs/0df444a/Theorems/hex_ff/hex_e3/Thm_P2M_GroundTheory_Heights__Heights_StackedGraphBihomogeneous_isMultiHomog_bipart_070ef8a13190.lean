-- Prove2me | Theorems.hex_ff.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_isMultiHomog_bipart_070ef8a13190
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_isMultiHomog_bipart_070ef8a13190
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:10.848822+00:00
-- url     : https://prove2.me/theorems/ffe3b988-1d29-5d99-bf54-944d027dd30f
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous is Multi Homog bipart 070ef8a13190: P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous is Multi Homog bipart 070ef8a13190
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous is Multi Homog bipart 070ef8a13190 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous is Multi Homog bipart 070ef8a13190 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L29-L38

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {T : Type} [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_isMultiHomog_bipart_070ef8a13190 (f : MRing (stackedBlocks T)) (p : ℕ × ℕ) :
    IsMultiHomog (bipart f p) (bidegree p.1 p.2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphBihomogeneous».«isMultiHomog_bipart» := P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_isMultiHomog_bipart_070ef8a13190
