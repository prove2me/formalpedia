-- Prove2me | Theorems.hex_e9.hex_1f.Thm_GlobalTheory_CompanionTheory_SkewWords_mul_left_mem
-- name    : GlobalTheory.CompanionTheory.SkewWords.mul_left_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:23:13.946763+00:00
-- url     : https://prove2.me/theorems/e91ff342-7eee-5a3a-ad33-a51c16d89e55
-- title:
--   Skew Words: mul left mem
-- statement:
--   The Skew Words construction uses the mul left mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L73-L81

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity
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
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewWords
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]
  (X : ι → Module.End ℂ V)

theorem GlobalTheory.CompanionTheory.SkewWords.mul_left_mem {m : ℕ} {T : Module.End ℂ V} (a : ι) (hT : T ∈ wspan X m) :
    X a * T ∈ wspan X (m + 1) := by sorry
