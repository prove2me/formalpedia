-- Prove2me | Theorems.hex_e8.hex_dc.Thm_GlobalTheory_CompanionTheory_SuppBound_psd_trace
-- name    : GlobalTheory.CompanionTheory.SuppBound.psd_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:25:03.875589+00:00
-- url     : https://prove2.me/theorems/e8dc6313-919a-517c-8155-bba376f3baed
-- title:
--   Supp Bound: psd trace
-- statement:
--   The Supp Bound construction uses the psd trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L72-L77

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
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
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SuppBound.psd_trace {A B : Matrix (Fin n) (Fin n) ℂ} (h : (B - A).PosSemidef) : A.trace.re ≤ B.trace.re := by sorry
