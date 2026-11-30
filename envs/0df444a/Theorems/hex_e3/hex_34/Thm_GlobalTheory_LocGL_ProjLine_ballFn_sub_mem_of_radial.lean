-- Prove2me | Theorems.hex_e3.hex_34.Thm_GlobalTheory_LocGL_ProjLine_ballFn_sub_mem_of_radial
-- name    : GlobalTheory.LocGL.ProjLine.ballFn_sub_mem_of_radial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:43:39.286915+00:00
-- url     : https://prove2.me/theorems/e33456e3-8d48-5f0f-897f-8d064c66c5f6
-- title:
--   Proj Line: ball Fn sub mem of radial
-- statement:
--   The Proj Line construction uses the ball Fn sub mem of radial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BallFnSubMemOfRadial.lean#L35-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BallFnSubMemOfRadial.lean#L35-L101

import Mathlib
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel OnePoint GlobalTheory.LocGL.ProjLine
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine

theorem GlobalTheory.LocGL.ProjLine.ballFn_sub_mem_of_radial (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (S : Submodule ℂ (OnePoint k → ℂ)) (hS : Stable S) (F : OnePoint k → ℂ) (hF : F ∈ S)
    (hrad : ∀ u x : k, valuation k u = 1 → F ((u * x : k) : OnePoint k) = F (x : OnePoint k))
    (h0 : ∃ r : k, r ≠ 0 ∧ ∀ x : k, valuation k x ≤ valuation k r → F (x : OnePoint k) = F ((0 : k) : OnePoint k))
    (hi : ∃ R : k, ∀ x : k, valuation k R < valuation k x → F (x : OnePoint k) = F ∞)
    (hne : F ((0 : k) : OnePoint k) ≠ F ∞) (ϖ : k) (hϖ : valuation k ϖ = uniformizer k) :
    ballFn 0 ϖ - ballFn 1 ϖ ∈ S := by sorry
