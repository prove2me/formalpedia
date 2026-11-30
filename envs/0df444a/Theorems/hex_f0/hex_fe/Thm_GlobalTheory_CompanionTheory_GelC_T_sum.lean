-- Prove2me | Theorems.hex_f0.hex_fe.Thm_GlobalTheory_CompanionTheory_GelC_T_sum
-- name    : GlobalTheory.CompanionTheory.GelC.T_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:04:50.785644+00:00
-- url     : https://prove2.me/theorems/f0fec3b8-2a06-523c-b2ce-de0ef1cde3a3
-- title:
--   Gel C: T sum
-- statement:
--   The Gel C construction uses the T sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L265-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L265-L272

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']

theorem GlobalTheory.CompanionTheory.GelC.T_sum (s : Bool) {ι : Type*} (t : Finset ι) (c : ι → ℂ) (Z : ι → Mat n) :
    (T s (∑ i ∈ t, c i • Z i) : Module.End ℂ (Sm n V)) = ∑ i ∈ t, kap s (c i) • T s (Z i) := by sorry
