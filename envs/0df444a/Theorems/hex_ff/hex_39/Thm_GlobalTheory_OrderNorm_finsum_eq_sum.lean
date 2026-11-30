-- Prove2me | Theorems.hex_ff.hex_39.Thm_GlobalTheory_OrderNorm_finsum_eq_sum
-- name    : GlobalTheory.OrderNorm.finsum_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:28.77547+00:00
-- url     : https://prove2.me/theorems/ff39e6cf-f5f7-52b1-a926-b2582f009adc
-- title:
--   Order Norm: finsum eq sum
-- statement:
--   The Order Norm construction uses the finsum eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L114-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L114-L177

import Mathlib
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open GlobalTheory
open GlobalTheory.OrderNorm

theorem GlobalTheory.OrderNorm.finsum_eq_sum {O R : Type*} [CommRing O] [CommRing R] [Algebra O R] (p : Ideal O)
    [p.IsPrime] (A B : Type*) [CommRing A] [Algebra O A] [IsLocalization.AtPrime A p]
    [IsLocalRing A] [CommRing B] [Algebra R B]
    [IsLocalization (Algebra.algebraMapSubmonoid R p.primeCompl) B] [Algebra A B] [Algebra O B]
    [IsScalarTower O R B] [IsScalarTower O A B] [Module.Finite A B]
    [Fintype (MaximalSpectrum B)] (f : PrimeSpectrum R → ℝ) :
    ∑ᶠ (m : PrimeSpectrum R) (_ : m.asIdeal.comap (algebraMap O R) = p), f m =
      ∑ n : MaximalSpectrum B, f (PrimeSpectrum.comap (algebraMap R B) n.toPrimeSpectrum) := by sorry
