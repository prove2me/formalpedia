-- Prove2me | Theorems.hex_f9.hex_6e.Thm_GlobalTheory_Branching_RankTwo_interlace_iff
-- name    : GlobalTheory.Branching.RankTwo.interlace_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:16:12.785318+00:00
-- url     : https://prove2.me/theorems/f96e9a29-8f6d-4aef-aa44-cba959d1bc7a
-- title:
--   Rank Two: interlace iff
-- statement:
--   The Rank Two construction uses the interlace iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L146-L148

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

theorem GlobalTheory.Branching.RankTwo.interlace_iff (lam : DomWeight 2) (mu : DomWeight 1) :
    Interlace h12 lam mu ↔ mu.w 0 ≤ lam.w 0 ∧ lam.w 1 ≤ mu.w 0 := by sorry
