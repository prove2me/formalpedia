-- Prove2me | Theorems.hex_fe.hex_02.Thm_GlobalTheory_CompanionTheory_LevBd_comm_ZA
-- name    : GlobalTheory.CompanionTheory.LevBd.comm_ZA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:55:00.662105+00:00
-- url     : https://prove2.me/theorems/fe02d218-208c-5cdd-85c8-f1d5729f4bbd
-- title:
--   Lev Bd: comm ZA
-- statement:
--   The Lev Bd construction uses the comm ZA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L144-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L144-L161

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
variable {D : R}

theorem GlobalTheory.CompanionTheory.LevBd.comm_ZA {Z : Bool → ι → ι → R}
    (hA : ∀ s a b, D * A s a b - A s a b * D =
      (if b = q then A (xor r s) a p else 0) - (if a = p then A (xor r s) q b else 0))
    (hZ : ∀ s a b, D * Z s a b - Z s a b * D =
      (if q = a then Z (xor r s) p b else 0) - (if b = p then Z (xor r s) a q else 0)) :
    D * (∑ s, ∑ a, ∑ b, Z s a b * A s a b) = (∑ s, ∑ a, ∑ b, Z s a b * A s a b) * D := by sorry
