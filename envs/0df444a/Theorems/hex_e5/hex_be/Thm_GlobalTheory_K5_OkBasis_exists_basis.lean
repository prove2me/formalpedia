-- Prove2me | Theorems.hex_e5.hex_be.Thm_GlobalTheory_K5_OkBasis_exists_basis
-- name    : GlobalTheory.K5.OkBasis.exists_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:47:56.591135+00:00
-- url     : https://prove2.me/theorems/e5bece6f-3a11-5c88-be12-c9bd43023dcf
-- title:
--   Ok Basis: exists basis
-- statement:
--   The Ok Basis construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L255-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L255-L271

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
variable [Algebra ℚ_[p] L]
variable [FiniteDimensional ℚ_[p] L]

theorem GlobalTheory.K5.OkBasis.exists_basis (hφ : ∀ z, v (fromInt p L z) ≤ 1) (h0 : 0 < v (p : L)) (h1 : v (p : L) < 1) :
    ∃ (E F : ℕ) (π : L) (κ : Fin F → L), 1 ≤ E ∧ v π ^ E = v (p : L) ∧ (∀ j, v (κ j) ≤ 1) ∧
      (∀ μ : Fin F → ℤ_[p], (∃ j, ¬ (p : ℤ_[p]) ∣ μ j) → v (∑ j, κ j * fromInt p L (μ j)) = 1) ∧
      ∀ x, v x ≤ 1 → ∃ l : Fin F → Fin E → ℤ_[p],
        x = ∑ j, ∑ s : Fin E, κ j * π ^ (s : ℕ) * fromInt p L (l j s) := by sorry
