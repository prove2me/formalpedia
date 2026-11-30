-- Prove2me | Theorems.hex_e3.hex_17.Thm_GlobalTheory_GenericCentre_exists_cdvr_centred_generic
-- name    : GlobalTheory.GenericCentre.exists_cdvr_centred_generic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:48:24.003763+00:00
-- url     : https://prove2.me/theorems/e317fad3-dfca-5eab-84f8-0a94f68113e2
-- title:
--   Generic Centre: exists cdvr centred generic
-- statement:
--   The Generic Centre construction uses the exists cdvr centred generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingPrimeDominance.lean#L27-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingPrimeDominance.lean#L27-L99

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingPrimeDominance
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.GenericCentre

theorem GlobalTheory.GenericCentre.exists_cdvr_centred_generic (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (A : Type) [CommRing A] [Algebra O A] [Algebra.FiniteType O A] (K : Type) [Field K] [Algebra A K] [Algebra O K]
    [IsScalarTower O A K] (hinj : Function.Injective (algebraMap O K))
    (hfrac : ∀ x : K, ∃ a b : A, algebraMap A K b ≠ 0 ∧ x * algebraMap A K b = algebraMap A K a)
    (p : Ideal A) (hp : p.IsPrime) (hker : RingHom.ker (algebraMap A K) ≤ p)
    (hm : (maximalIdeal O).map (algebraMap O A) ≤ p) (d : ℕ) (hd : (d : Cardinal) ≤ Algebra.trdeg O K) :
    ∃ (T : CDVR) (f : A →+* T.V) (ψ : K →+* T.Fr),
      (algebraMap T.V T.Fr).comp f = ψ.comp (algebraMap A K) ∧ IsLocalHom (f.comp (algebraMap O A)) ∧
      TrdegGe ((maximalIdeal T.V).comap f).ResidueField d := by sorry
