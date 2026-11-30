-- Prove2me | Theorems.hex_f8.hex_66.Thm_PositivityTheory_KB_SimplicialChains_hD_spec
-- name    : PositivityTheory.KB.SimplicialChains.hD_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:22.169163+00:00
-- url     : https://prove2.me/theorems/f866c548-8418-5045-ae78-c0c67c755817
-- title:
--   Simplicial Chains: h D spec
-- statement:
--   The Simplicial Chains construction uses the h D spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L135-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L135-L144

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]

theorem PositivityTheory.KB.SimplicialChains.hD_spec (a : G) (n : ℕ) (c : HC G (n + 1)) :
    hbd G (n + 1) (hD a (n + 1) c) + hD a n (hbd G n c) = c - rho a (n + 1) c := by sorry
