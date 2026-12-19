-- Prove2me | Theorems.hex_e5.hex_97.Thm_GlobalTheory_HilbertThetaSeries_IsoP_prime_not_dvd_of_neg_one_pow_mul_modEq_one
-- name    : GlobalTheory.HilbertThetaSeries.IsoP.prime_not_dvd_of_neg_one_pow_mul_modEq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:02:48.862996+00:00
-- url     : https://prove2.me/theorems/e597177d-2428-59f0-be86-5f3a075531c0
-- title:
--   Iso P: prime not dvd of neg one pow mul mod Eq one
-- statement:
--   The Iso P construction uses the prime not dvd of neg one pow mul mod Eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IntMatrixIsometryPrimeOrderLatticeStability.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IntMatrixIsometryPrimeOrderLatticeStability.lean#L45-L52

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_2d.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IntMatrixIsometryPrimeOrderLatticeStability
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.IsoP
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.HilbertThetaSeries.IsoP.prime_not_dvd_of_neg_one_pow_mul_modEq_one {p : ℕ} (hp : p.Prime) {t : ℕ} {k : ℕ} (h : (-1) ^ k * (t : ℤ) ≡ 1 [ZMOD p]) : ¬ (p : ℤ) ∣ t := by sorry
