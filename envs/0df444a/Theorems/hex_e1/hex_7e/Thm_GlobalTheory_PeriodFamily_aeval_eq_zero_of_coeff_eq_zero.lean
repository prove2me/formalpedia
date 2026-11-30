-- Prove2me | Theorems.hex_e1.hex_7e.Thm_GlobalTheory_PeriodFamily_aeval_eq_zero_of_coeff_eq_zero
-- name    : GlobalTheory.PeriodFamily.aeval_eq_zero_of_coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:48:14.557162+00:00
-- url     : https://prove2.me/theorems/e17efed2-d816-513c-852f-4f256a3256f8
-- title:
--   Period Family: aeval eq zero of coeff eq zero
-- statement:
--   The Period Family construction uses the aeval eq zero of coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorPolynomialEvalAlgebraMulOfProdEqZero.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorPolynomialEvalAlgebraMulOfProdEqZero.lean#L36-L46

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_da.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWordEqCoeff
import Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraMulOfProdEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.PeriodFamily
variable {I : Type} [Fintype I] [DecidableEq I] {D : Type} [CommRing D]
variable [Algebra ℂ D]

theorem GlobalTheory.PeriodFamily.aeval_eq_zero_of_coeff_eq_zero {N : ℕ} {t : I → D}
    (ht : ∀ s : Fin (N + 1) → I, ∏ a, t (s a) = 0) (P : MvPolynomial I ℂ)
    (hP : ∀ m : I →₀ ℕ, m.degree < N + 1 → P.coeff m = 0) : MvPolynomial.aeval t P = 0 := by sorry
