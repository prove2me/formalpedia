-- Prove2me | Theorems.hex_e4.hex_04.Thm_GlobalTheory_Branching_RankTwo_mono_mem
-- name    : GlobalTheory.Branching.RankTwo.mono_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:03.611055+00:00
-- url     : https://prove2.me/theorems/e40456e4-d08f-5ed2-bcbe-18ab10ba031d
-- title:
--   Rank Two: mono mem
-- statement:
--   The Rank Two construction uses the mono mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L98-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L98-L110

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

theorem GlobalTheory.Branching.RankTwo.mono_mem (lam : DomWeight 2) (a b : ℕ) (hab : ((a + b : ℕ) : ℤ) = lam.w 0 - lam.w 1) :
    (X (0, 0) ^ a * X (1, 0) ^ b : MvPolynomial (Fin 2 × Fin 2) ℂ) ∈ nablaSq ℂ 2 lam := by sorry
