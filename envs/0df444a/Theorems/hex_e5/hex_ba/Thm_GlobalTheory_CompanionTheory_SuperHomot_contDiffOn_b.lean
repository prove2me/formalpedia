-- Prove2me | Theorems.hex_e5.hex_ba.Thm_GlobalTheory_CompanionTheory_SuperHomot_contDiffOn_b
-- name    : GlobalTheory.CompanionTheory.SuperHomot.contDiffOn_b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:27.456764+00:00
-- url     : https://prove2.me/theorems/e5bafd34-8a1d-5b78-ab10-7b434232383c
-- title:
--   Super Homot: cont Diff On b
-- statement:
--   The Super Homot construction uses the cont Diff On b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeHomotopy.lean#L179-L188

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.CompanionTheory.SuperHomot.contDiffOn_b {U : Set (I → ℝ)} (K : (I → ℝ) × (I → ℝ) → (V →L[ℂ] V)) (A : V →L[ℂ] V)
    (c : I → (V →L[ℂ] V)) (o : I → ℝ) (s : ℝ) (hK : ContDiffOn ℝ ∞ K (U ×ˢ U))
    (hm : ∀ v ∈ U, path o s v ∈ U ×ˢ U) :
    ContDiffOn ℝ 1 (fun v => trL (A * (∑ j, (v - o) j • c j) * K (path o s v))) U := by sorry
