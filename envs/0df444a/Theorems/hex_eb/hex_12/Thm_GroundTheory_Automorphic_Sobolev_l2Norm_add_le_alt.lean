-- Prove2me | Theorems.hex_eb.hex_12.Thm_GroundTheory_Automorphic_Sobolev_l2Norm_add_le_alt
-- name    : GroundTheory.Automorphic.Sobolev.l2Norm_add_le_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:07:43.672889+00:00
-- url     : https://prove2.me/theorems/eb129d3c-8731-473c-9456-c894449bbd60
-- title:
--   Sobolev: l2 Norm add le alt
-- statement:
--   The Sobolev construction uses the l2 Norm add le alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L81-L85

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

theorem GroundTheory.Automorphic.Sobolev.l2Norm_add_le_alt {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : l2n (fun x ↦ f x + g x) ≤ l2n f + l2n g := by sorry
