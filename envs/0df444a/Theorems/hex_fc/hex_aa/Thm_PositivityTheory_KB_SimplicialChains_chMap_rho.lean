-- Prove2me | Theorems.hex_fc.hex_aa.Thm_PositivityTheory_KB_SimplicialChains_chMap_rho
-- name    : PositivityTheory.KB.SimplicialChains.chMap_rho
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:53:53.444991+00:00
-- url     : https://prove2.me/theorems/fcaa8cde-89e1-447c-896e-475817dfbcee
-- title:
--   Simplicial Chains: ch Map rho
-- statement:
--   The Simplicial Chains construction uses the ch Map rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L146-L151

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

theorem PositivityTheory.KB.SimplicialChains.chMap_rho (g a : G) (n : ℕ) (c : HC G n) :
    chMap (g * ·) n (rho a n c) = rho a n (chMap (g * ·) n c) := by sorry
