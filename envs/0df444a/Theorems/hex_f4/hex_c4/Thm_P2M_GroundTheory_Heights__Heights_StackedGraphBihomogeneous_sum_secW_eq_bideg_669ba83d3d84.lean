-- Prove2me | Theorems.hex_f4.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_sum_secW_eq_bideg_669ba83d3d84
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_sum_secW_eq_bideg_669ba83d3d84
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:12.706043+00:00
-- url     : https://prove2.me/theorems/f4c4a61c-6b77-5a8f-83a5-981811e12fd1
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous sum sec W eq bideg 669ba83d3d84: P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous sum sec W eq bideg 669ba83d3d84
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous sum sec W eq bideg 669ba83d3d84 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous sum sec W eq bideg 669ba83d3d84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L48-L53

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

theorem P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_sum_secW_eq_bideg_669ba83d3d84 (m : (Σ κ, stackedBlocks T κ) →₀ ℕ) :
    ∑ s, secW s * m s = (bideg m).2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphBihomogeneous».«sum_secW_eq_bideg» := P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_sum_secW_eq_bideg_669ba83d3d84
