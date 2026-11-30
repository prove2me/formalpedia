-- Prove2me | Theorems.hex_f4.hex_19.Thm_PositivityTheory_KB_SimplicialChains_hD_left
-- name    : PositivityTheory.KB.SimplicialChains.hD_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:28:33.03186+00:00
-- url     : https://prove2.me/theorems/f419b776-366e-4cf0-ba79-6dcdc66d9c33
-- title:
--   Simplicial Chains: h D left
-- statement:
--   The Simplicial Chains construction uses the h D left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L153-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L153-L164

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

theorem PositivityTheory.KB.SimplicialChains.hD_left (g a : G) (n : ℕ) (c : HC G n) :
    hD a n (chMap (g * ·) n c) = chMap (g * ·) (n + 1) (hD a n c) := by sorry
