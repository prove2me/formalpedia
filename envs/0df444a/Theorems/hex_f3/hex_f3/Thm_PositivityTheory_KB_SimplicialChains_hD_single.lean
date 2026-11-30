-- Prove2me | Theorems.hex_f3.hex_f3.Thm_PositivityTheory_KB_SimplicialChains_hD_single
-- name    : PositivityTheory.KB.SimplicialChains.hD_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:19:42.924456+00:00
-- url     : https://prove2.me/theorems/f3f3a4e6-22a7-5ee1-9957-51f5d0282fe0
-- title:
--   Simplicial Chains: h D single
-- statement:
--   The Simplicial Chains construction uses the h D single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L109-L113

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

theorem PositivityTheory.KB.SimplicialChains.hD_single (a : G) (n : ℕ) (t : Fin (n + 1) → G) :
    hD a (n + 1) (Finsupp.single t 1) =
      cone (t 0) (n + 1) (Finsupp.single t 1 - rho a (n + 1) (Finsupp.single t 1)
        - hD a n (hbd G n (Finsupp.single t 1))) := by sorry
