-- Prove2me | Theorems.hex_f1.hex_52.Thm_GlobalTheory_Branching_RankTwo_below_ext
-- name    : GlobalTheory.Branching.RankTwo.below_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:33:51.734849+00:00
-- url     : https://prove2.me/theorems/f152b58e-2777-5e33-8c54-e33de9095491
-- title:
--   Rank Two: below ext
-- statement:
--   The Rank Two construction uses the below ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L280-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L280-L285

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.RankTwo
variable {H : Type} [Group H] {ι : H →* GL (Fin 1) ℂ}

theorem GlobalTheory.Branching.RankTwo.below_ext {lam : DomWeight 2} {mu nu : Below h12 lam} (h : mu.1.w 0 = nu.1.w 0) : mu = nu := by sorry
