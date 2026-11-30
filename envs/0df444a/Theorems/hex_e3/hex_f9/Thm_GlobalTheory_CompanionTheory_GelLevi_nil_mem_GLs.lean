-- Prove2me | Theorems.hex_e3.hex_f9.Thm_GlobalTheory_CompanionTheory_GelLevi_nil_mem_GLs
-- name    : GlobalTheory.CompanionTheory.GelLevi.nil_mem_GLs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:29:31.272376+00:00
-- url     : https://prove2.me/theorems/e3f928de-3071-5974-b4e2-dea9fe2d2df8
-- title:
--   Gel Levi: nil mem GLs
-- statement:
--   The Gel Levi construction uses the nil mem GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L243-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L243-L262

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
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
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.GelLevi.nil_mem_GLs (blk : Fin n → ℕ) {u : Mat n} (hu : ∀ a b, ¬ blk a < blk b → (u - 1) a b = 0) : u ∈ GLs n := by sorry
