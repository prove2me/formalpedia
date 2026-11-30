-- Prove2me | Theorems.hex_e4.hex_3f.Thm_GlobalTheory_T_valuation_prime_pow_mul_le_one_of_not_dvd_different
-- name    : GlobalTheory.T.valuation_prime_pow_mul_le_one_of_not_dvd_different
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:37:55.4643+00:00
-- url     : https://prove2.me/theorems/e43f54a1-5455-4809-995d-cd7b6bff20ee
-- title:
--   T: valuation prime pow mul le one of not dvd different
-- statement:
--   The T construction uses the valuation prime pow mul le one of not dvd different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatCastPowMulValuationLeOneOfNotPowSuccDvdDifferStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatCastPowMulValuationLeOneOfNotPowSuccDvdDifferStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastPowMulValuationLeOneOfNotPowSuccDvdDiffer
import Mathlib
import Definitions.hex_65.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastPowMulValuationLeOneOfNotPowSuccDvdDifferStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_prime_pow_mul_le_one_of_not_dvd_different : ∀ (l c : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (la : HeightOneSpectrum (𝓞 L)), ((l : ℕ) : 𝓞 L) ∈ la.asIdeal → ¬ la.asIdeal ^ (c + 1) ∣ differentIdeal (𝓞 K) (𝓞 L) → ∀ y : L, (∀ d ∈ differentIdeal (𝓞 K) (𝓞 L), la.valuation L (y * (d : L)) ≤ 1) → la.valuation L ((l : L) ^ c * y) ≤ 1 := by sorry
