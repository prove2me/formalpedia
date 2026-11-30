-- Prove2me | Theorems.hex_e5.hex_6f.Thm_GlobalTheory_CompanionTheory_Schur_schur_memLp
-- name    : GlobalTheory.CompanionTheory.Schur.schur_memLp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T12:12:05.71627+00:00
-- url     : https://prove2.me/theorems/e56f5951-11bd-4af9-90e0-de6def8925f6
-- title:
--   Schur: schur mem Lp
-- statement:
--   The Schur construction uses the schur mem Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurOpOfSchurL.lean#L19-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurOpOfSchurL.lean#L19-L58

import Mathlib
import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_cf.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurOpOfSchurL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Schur
open PositivityTheory.Rg.BcB.E1
variable {α : Type} [MeasurableSpace α] {ν : Measure α}

theorem GlobalTheory.CompanionTheory.Schur.schur_memLp (hS : SchurL) [SFinite ν] (k : α → α → ℂ) (A : ℝ≥0∞)
    (hk : Measurable (Function.uncurry k)) (hA : A ≠ ⊤)
    (hr : ∀ x, ∫⁻ y, ‖k x y‖ₑ ∂ν ≤ A) (hc : ∀ y, ∫⁻ x, ‖k x y‖ₑ ∂ν ≤ A)
    (g : α → ℂ) (hg : MemLp g 2 ν) :
    MemLp (fun x => ∫ y, k x y * g y ∂ν) 2 ν ∧
      eLpNorm (fun x => ∫ y, k x y * g y ∂ν) 2 ν ≤ A * eLpNorm g 2 ν ∧
      ∀ᵐ x ∂ν, Integrable (fun y => k x y * g y) ν := by sorry
