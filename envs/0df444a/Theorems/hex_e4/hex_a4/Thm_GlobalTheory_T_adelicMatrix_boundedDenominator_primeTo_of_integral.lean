-- Prove2me | Theorems.hex_e4.hex_a4.Thm_GlobalTheory_T_adelicMatrix_boundedDenominator_primeTo_of_integral
-- name    : GlobalTheory.T.adelicMatrix_boundedDenominator_primeTo_of_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:02:34.969477+00:00
-- url     : https://prove2.me/theorems/e4a47906-e001-5262-995f-a9b8c5c26841
-- title:
--   T: adelic Matrix bounded Denominator prime To of integral
-- statement:
--   The T construction uses the adelic Matrix bounded Denominator prime To of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicMatrixBoundedDenominatorPrimeToOfIntegralStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicMatrixBoundedDenominatorPrimeToOfIntegralStatement.lean#L9-L10

import Mathlib
import Definitions.hex_80.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicMatrixBoundedDenominatorPrimeToOfIntegral
import Mathlib
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BndMul
import Definitions.hex_12.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedPrimeToDenomGLAndInvOfEqOneOffFinite
import Definitions.hex_1d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicMatrixBoundedDenominatorPrimeToOfIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicMatrix_boundedDenominator_primeTo_of_integral : ∀ {E : Type} [Field E] [NumberField E] (p : ℕ), p.Prime → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)), (∀ Q : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ Q.asIdeal → ∀ i j, Valued.v ((A i j) Q) ≤ 1) → GlobalTheory.StdAtPrime.Bnd p A := by sorry
