-- Prove2me | Theorems.hex_f4.hex_98.Thm_GlobalTheory_HermGauss_line_step
-- name    : GlobalTheory.HermGauss.line_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:03:13.13369+00:00
-- url     : https://prove2.me/theorems/f498a1a9-5435-5a17-95ea-cf425b641d20
-- title:
--   Herm Gauss: line step
-- statement:
--   The Herm Gauss construction uses the line step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardMulCardOrth.lean#L238-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardMulCardOrth.lean#L238-L276

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
import Definitions.hex_ce.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSignStatement
import Definitions.hex_3b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompSurjective
import Definitions.hex_2f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardMulCardOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.HermGauss
variable {R : Type} [CommRing R] {σ : R →+* R} {M : Type} [AddCommGroup M] [Module R M]
  {φ : M → ℂ} {β : M → M → ℂ}

theorem GlobalTheory.HermGauss.line_step (h : IsHerm σ φ β) (hσ : ∀ a, σ (σ a) = a) {w : R} (hw : w + σ w = 1) {x : M}
    {P : Ideal R} [hP : P.IsMaximal] [Finite (R ⧸ P)] (hx : ∀ a, a ∈ P ↔ a • x = 0) {a₀ : R}
    (ha : φ (a₀ • x) ≠ 1) :
    (∀ a ∈ P, σ a ∈ P) ∧ β ((a₀ * σ a₀) • x) (w • x) ≠ 1 ∧
      ((∃ a, a - σ a ∉ P) → ∃ m : ℝ, 0 < m ∧ ∑ᶠ q : R ⧸ P, φ (Quotient.out q • x) = -(m : ℂ)) := by sorry
