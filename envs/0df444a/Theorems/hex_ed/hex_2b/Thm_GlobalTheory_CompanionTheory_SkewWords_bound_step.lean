-- Prove2me | Theorems.hex_ed.hex_2b.Thm_GlobalTheory_CompanionTheory_SkewWords_bound_step
-- name    : GlobalTheory.CompanionTheory.SkewWords.bound_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:20:12.17094+00:00
-- url     : https://prove2.me/theorems/ed2b3a3f-77b2-54ac-95c8-de40433ea8ec
-- title:
--   Skew Words: bound step
-- statement:
--   The Skew Words construction uses the bound step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L214-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraEstimateForRegularity.lean#L214-L254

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

theorem GlobalTheory.CompanionTheory.SkewWords.bound_step (hs : ∀ i u v, ⟪X i u, v⟫_ℂ = -⟪u, X i v⟫_ℂ) (c : ι → ι → ι → ℝ)
    (hc : ∀ i j, X i * X j - X j * X i = ∑ k, (c i j k : ℂ) • X k) (m : ℕ)
    (h0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, bsum X m u ≤ C * qsum X m u)
    (h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, bsum X (m + 1) u ≤ C * qsum X (m + 1) u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, bsum X (m + 2) u ≤ C * qsum X (m + 2) u := by sorry
