-- Prove2me | Theorems.hex_f9.hex_2d.Thm_GlobalTheory_CompanionTheory_LevBd_ad_A
-- name    : GlobalTheory.CompanionTheory.LevBd.ad_A
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:55.425962+00:00
-- url     : https://prove2.me/theorems/f92d4970-157f-5654-8c35-d3a0cda97f53
-- title:
--   Lev Bd: ad A
-- statement:
--   The Lev Bd construction uses the ad A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L85-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L85-L117

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
variable {A C : Bool → ι → ι → R} {Sx : ι → ι → Prop} [DecidableRel Sx] {r : Bool} {p q : ι}

theorem GlobalTheory.CompanionTheory.LevBd.ad_A (haa : ∀ s a b t c d, A s a b * A t c d + A t c d * A s a b = 0)
    (hac : ∀ s a b t c d, A s a b * C t c d + C t c d * A s a b = if s = t ∧ a = c ∧ b = d ∧ Sx a b then 1 else 0)
    (a0 : ∀ s a b, ¬Sx a b → A s a b = 0) (hp : ∀ c, Sx p c ↔ Sx q c) (hq : ∀ a, Sx a p ↔ Sx a q)
    (u : Bool) (a c : ι) :
    adA A C r p q * A u a c - A u a c * adA A C r p q =
      (if c = q then A (xor r u) a p else 0) - (if a = p then A (xor r u) q c else 0) := by sorry
