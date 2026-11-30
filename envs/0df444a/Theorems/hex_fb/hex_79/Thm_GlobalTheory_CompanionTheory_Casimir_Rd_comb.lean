-- Prove2me | Theorems.hex_fb.hex_79.Thm_GlobalTheory_CompanionTheory_Casimir_Rd_comb
-- name    : GlobalTheory.CompanionTheory.Casimir.Rd_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:54:09.244131+00:00
-- url     : https://prove2.me/theorems/fb7912af-625f-56ea-81cf-bf3e60f21971
-- title:
--   Casimir: Rd comb
-- statement:
--   The Casimir construction uses the Rd comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirOperatorFormula.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirOperatorFormula.lean#L50-L60

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_7c.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirOperatorFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Casimir
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.Casimir.Rd_comb (X : Mat n) (σ : ℂ) {u v : Mat n → V} {g : Mat n} (hu : DifferentiableAt ℝ u g)
    (hv : DifferentiableAt ℝ v g) :
    Rd X ((1 / 2 : ℂ) • (u + σ • v)) g = (1 / 2 : ℂ) • (Rd X u g + σ • Rd X v g) := by sorry
