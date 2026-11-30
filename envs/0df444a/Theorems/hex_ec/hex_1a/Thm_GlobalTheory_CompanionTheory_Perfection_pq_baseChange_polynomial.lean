-- Prove2me | Theorems.hex_ec.hex_1a.Thm_GlobalTheory_CompanionTheory_Perfection_pq_baseChange_polynomial
-- name    : GlobalTheory.CompanionTheory.Perfection.pq_baseChange_polynomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:05:03.625519+00:00
-- url     : https://prove2.me/theorems/ec1a677c-c426-5a0e-95d9-a026c4766e99
-- title:
--   Perfection: pq base Change polynomial
-- statement:
--   The Perfection construction uses the pq base Change polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PqBaseChangePolynomial.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PqBaseChangePolynomial.lean#L9-L59

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_f8.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorGeneratedLiftStatement
import Definitions.hex_80.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PqBaseChangePolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Perfection

theorem GlobalTheory.CompanionTheory.Perfection.pq_baseChange_polynomial : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A](B : Type) [CommRing B] [Algebra A B] (K : Type) [CommRing K] [Algebra A K] (i : Polynomial A →ₐ[A] B) (h : Polynomial A), Pf p A → Pf p K → PQ p (i : Polynomial A →+* B) (Ideal.span {h}) → ∃ i₁ : Polynomial K →+* B ⊗[A] K, PQ p i₁ (Ideal.span {h.map (algebraMap A K)}) ∧ (∀ a, i₁ (Polynomial.C a) = (1 : B) ⊗ₜ[A] a) ∧ i₁ Polynomial.X = i Polynomial.X ⊗ₜ[A] (1 : K) := by sorry
