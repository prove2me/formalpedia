-- Prove2me | Theorems.hex_e5.hex_4e.Thm_GlobalTheory_T_polynomial_ring_irreducible_prime_reduction
-- name    : GlobalTheory.T.polynomial_ring_irreducible_prime_reduction
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:56:42.469814+00:00
-- url     : https://prove2.me/theorems/e54e128c-cc6d-5f73-bc1e-08eedd960a32
-- title:
--   T: polynomial ring irreducible prime reduction
-- statement:
--   The T construction uses the polynomial ring irreducible prime reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialRingIrreduciblePrimeReduction.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialRingIrreduciblePrimeReduction.lean#L7-L8

import Mathlib
import Definitions.hex_49.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormGramSize
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialRingIrreduciblePrimeReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polynomial_ring_irreducible_prime_reduction : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F), A = Algebra.adjoin k (Set.range u) → ∀ t : A, Irreducible t → Prime t ∧ ∃ m : ℕ, d = m + 1 ∧ ∃ y : Fin m → A, IsTranscendenceBasis k (fun j => Ideal.Quotient.mk (Ideal.span {t}) (y j)) := by sorry
