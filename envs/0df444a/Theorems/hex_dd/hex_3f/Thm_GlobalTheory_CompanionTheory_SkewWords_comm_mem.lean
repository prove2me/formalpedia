-- Prove2me | Theorems.hex_dd.hex_3f.Thm_GlobalTheory_CompanionTheory_SkewWords_comm_mem
-- name    : GlobalTheory.CompanionTheory.SkewWords.comm_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:18.519472+00:00
-- url     : https://prove2.me/theorems/dd3f04f9-f81e-5563-a801-a70709304091
-- title:
--   Skew Words: comm mem
-- statement:
--   The Skew Words construction uses the comm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L93-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L93-L104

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

theorem GlobalTheory.CompanionTheory.SkewWords.comm_mem (c : ι → ι → ι → ℝ) (hc : ∀ i j, X i * X j - X j * X i = ∑ k, (c i j k : ℂ) • X k)
    (i : ι) (w : List ι) : X i * wd X w - wd X w * X i ∈ wspan X w.length := by sorry
