-- Prove2me | Theorems.hex_f5.hex_31.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_le_of_abs_le
-- name    : GroundTheory.Automorphic.Sobolev.l2Norm_le_of_abs_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:02:49.058169+00:00
-- url     : https://prove2.me/theorems/f53171c8-4ab0-4c64-8437-7dddedc50095
-- title:
--   Sobolev: l2 Norm le of abs le
-- statement:
--   The Sobolev construction uses the l2 Norm le of abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L76-L79

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.l2Norm_le_of_abs_le {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume)
    (_hf : AEStronglyMeasurable f volume) (h : ∀ x, |f x| ≤ g x) : l2n f ≤ l2n g := by sorry
