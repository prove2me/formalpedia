-- Prove2me | Theorems.hex_fc.hex_b0.Thm_GlobalTheory_T_mvPolynomialDelta_supported_linear_mod_prime
-- name    : GlobalTheory.T.mvPolynomialDelta_supported_linear_mod_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:07:19.825538+00:00
-- url     : https://prove2.me/theorems/fcb07c3a-5b9e-569c-a79e-8b2a79976a8c
-- title:
--   T: mv Polynomial Delta supported linear mod prime
-- statement:
--   The T construction uses the mv Polynomial Delta supported linear mod prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MvPolynomialDeltaSupportedLinearModPrimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MvPolynomialDeltaSupportedLinearModPrimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_16.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MvPolynomialDeltaSupportedLinearModPrime
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_bb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MvPolynomialDeltaSupportedLinearModPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mvPolynomialDelta_supported_linear_mod_prime : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (D : Delta l A) (i : ℕ), ∀ s ∈ MvPolynomial.supported A (Set.Iic i), (polyDelta D).δ s ∈ MvPolynomial.supported A (Set.Iic (i + 1)) ∧ ∃ a ∈ MvPolynomial.supported A (Set.Iic i), ∃ b ∈ MvPolynomial.supported A (Set.Iic i), (polyDelta D).δ s - (a * MvPolynomial.X (i + 1) + b) ∈ Ideal.span {(l : MvPolynomial ℕ A)} := by sorry
