-- Prove2me | Theorems.hex_f8.hex_2e.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_tsum_eq_tsum_quotient
-- name    : GroundTheory.Automorphic.GJGlobal.Unfold.tsum_eq_tsum_quotient
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:42:58.608772+00:00
-- url     : https://prove2.me/theorems/f82e3c98-eae2-45ae-b3a9-a7fb756bcb31
-- title:
--   Unfold: tsum eq tsum quotient
-- statement:
--   The Unfold construction uses the tsum eq tsum quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L12-L31

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold

theorem GroundTheory.Automorphic.GJGlobal.Unfold.tsum_eq_tsum_quotient {α : Type*} [Group α] (s : Subgroup α) (f : α → ℝ≥0∞) :
    ∑' a, f a = ∑' c : α ⧸ s, ∑' b : s, f (c.out * b) := by sorry
