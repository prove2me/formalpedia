-- Prove2me | Theorems.hex_e5.hex_76.Thm_PositivityTheory_KB_SimplicialChains_chMap_cone
-- name    : PositivityTheory.KB.SimplicialChains.chMap_cone
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:28:13.061603+00:00
-- url     : https://prove2.me/theorems/e576f1ab-74e3-4d6c-a6b6-b453579eacbd
-- title:
--   Simplicial Chains: ch Map cone
-- statement:
--   The Simplicial Chains construction uses the ch Map cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L53-L56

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
variable {X Y Z : Type}

theorem PositivityTheory.KB.SimplicialChains.chMap_cone (f : X → Y) (a : X) (n : ℕ) (c : HC X n) :
    chMap f (n + 1) (cone a n c) = cone (f a) n (chMap f n c) := by sorry
