-- Prove2me | Theorems.hex_ff.hex_3a.Thm_GlobalTheory_CompanionTheory_LevBd_comm_mul
-- name    : GlobalTheory.CompanionTheory.LevBd.comm_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:37.242261+00:00
-- url     : https://prove2.me/theorems/ff3a9573-fed9-558e-8cb0-311f022bf4c4
-- title:
--   Lev Bd: comm mul
-- statement:
--   The Lev Bd construction uses the comm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L119-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L119-L120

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

theorem GlobalTheory.CompanionTheory.LevBd.comm_mul (D x y : R) : D * (x * y) - (x * y) * D = (D * x - x * D) * y + x * (D * y - y * D) := by sorry
