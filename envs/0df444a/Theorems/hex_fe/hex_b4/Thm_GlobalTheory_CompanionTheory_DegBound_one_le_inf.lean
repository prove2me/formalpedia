-- Prove2me | Theorems.hex_fe.hex_b4.Thm_GlobalTheory_CompanionTheory_DegBound_one_le_inf
-- name    : GlobalTheory.CompanionTheory.DegBound.one_le_inf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:28.263507+00:00
-- url     : https://prove2.me/theorems/feb48a87-920e-4dd1-b214-9df479b24809
-- title:
--   Deg Bound: one le inf
-- statement:
--   The Deg Bound construction uses the one le inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L69-L74

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound

theorem GlobalTheory.CompanionTheory.DegBound.one_le_inf (hI : MulI) {n k : ℕ} (Y : Matrix (Fin k) (Fin n) ℂ) (A : Matrix (Fin n) (Fin k) ℂ)
    (h : Y * A = 1) : 1 ≤ (((n : ℝ) * k) * sz Y ^ 2) ^ k * nI A := by sorry
