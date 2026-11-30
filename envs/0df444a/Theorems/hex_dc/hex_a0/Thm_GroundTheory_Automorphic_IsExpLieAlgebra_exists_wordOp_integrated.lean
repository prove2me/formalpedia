-- Prove2me | Theorems.hex_dc.hex_a0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_wordOp_integrated
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.exists_wordOp_integrated
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:43:51.228601+00:00
-- url     : https://prove2.me/theorems/dca06966-baa8-5e25-bf7f-388b0eb19d46
-- title:
--   Is Exp Lie Algebra: exists word Op integrated
-- statement:
--   The Is Exp Lie Algebra construction uses the exists word Op integrated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L242-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L242-L249

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory NormedSpace Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts μ]

theorem GroundTheory.Automorphic.IsExpLieAlgebra.exists_wordOp_integrated (hπ : ∀ g, ‖π g‖ ≤ 1) {f : G → ℂ} (hf : h.IsTestFunction f) :
    ∀ {k : ℕ} (Y : Fin k → 𝔤), ∃ f' : G → ℂ, h.IsTestFunction f' ∧
      ∀ x : E, h.wordOp π Y (π.integrated μ f x) = π.integrated μ f' x
  := by sorry
