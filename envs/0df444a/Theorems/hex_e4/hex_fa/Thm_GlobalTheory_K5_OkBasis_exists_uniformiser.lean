-- Prove2me | Theorems.hex_e4.hex_fa.Thm_GlobalTheory_K5_OkBasis_exists_uniformiser
-- name    : GlobalTheory.K5.OkBasis.exists_uniformiser
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:48:43.577289+00:00
-- url     : https://prove2.me/theorems/e4fac9c2-d40c-5036-90f3-0dd9d47c4da5
-- title:
--   Ok Basis: exists uniformiser
-- statement:
--   The Ok Basis construction uses the exists uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L163-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L163-L188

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

theorem GlobalTheory.K5.OkBasis.exists_uniformiser (hφ : ∀ z, v (fromInt p L z) ≤ 1) (h0 : 0 < v (p : L)) (h1 : v (p : L) < 1) :
    ∃ (π : L) (E : ℕ), 0 < v π ∧ v π < 1 ∧ (∀ x, v x < 1 → v x ≤ v π) ∧ 1 ≤ E ∧ v π ^ E = v (p : L) := by sorry
