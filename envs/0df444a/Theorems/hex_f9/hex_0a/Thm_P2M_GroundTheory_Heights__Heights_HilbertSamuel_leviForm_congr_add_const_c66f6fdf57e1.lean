-- Prove2me | Theorems.hex_f9.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_congr_add_const_c66f6fdf57e1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_congr_add_const_c66f6fdf57e1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:59:52.616264+00:00
-- url     : https://prove2.me/theorems/f90a8ee0-c75c-5bcb-ba7f-01beac9274e8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form congr add const c66f6fdf57e1: P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form congr add const c66f6fdf57e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form congr add const c66f6fdf57e1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form congr add const c66f6fdf57e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EventuallyBlocksNeZero.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EventuallyBlocksNeZero.lean#L20-L27

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_63.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersection
import Definitions.hex_76.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EventuallyBlocksNeZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_congr_add_const_c66f6fdf57e1 {N : Type} [Fintype N] {φ ψ : (N → ℂ) → ℝ} {z : N → ℂ} (c : ℝ)
    (h : φ =ᶠ[𝓝 z] fun w => ψ w + c) (w : N → ℂ) : leviForm φ z w = leviForm ψ z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«leviForm_congr_add_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_congr_add_const_c66f6fdf57e1
