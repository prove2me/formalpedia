-- Prove2me | Theorems.hex_df.hex_1f.Thm_GlobalTheory_BasePairs_exists_tw_sum
-- name    : GlobalTheory.BasePairs.exists_tw_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:28:56.540508+00:00
-- url     : https://prove2.me/theorems/df1f11b4-0046-5e81-82a8-959c245e56f1
-- title:
--   Base Pairs: exists tw sum
-- statement:
--   The Base Pairs construction uses the exists tw sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsQuotOfAdmissible.lean#L36-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsQuotOfAdmissible.lean#L36-L77

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_81.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsQuotOfAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {k : Type} [Field k] [Algebra O k]

theorem GlobalTheory.BasePairs.exists_tw_sum [IsTopologicalRing LL] {lam : O} (T T' : LocLat G Qp LL O) (θ : G →* Oˣ)
    (hθ : Continuous fun g => algebraMap O LL (θ g)) (A A' : Ob k G)
    (q : ↥(twLat T θ hθ).L.T →ₗ[O] (Fin A.m → k)) (q' : ↥(twLat T' θ hθ).L.T →ₗ[O] (Fin A'.m → k))
    (h : Onto (twLat T θ hθ) A q) (hk : KerIs lam q) (h' : Onto (twLat T' θ hθ) A' q') (hk' : KerIs lam q') :
    ∃ (C : Ob k G) (r : ↥(twLat (AdmClosure.prodLoc T T') θ hθ).L.T →ₗ[O] (Fin C.m → k))
      (f : LatHom (twLat T θ hθ).L (twLat (AdmClosure.prodLoc T T') θ hθ).L)
      (g : LatHom (twLat T' θ hθ).L (twLat (AdmClosure.prodLoc T T') θ hθ).L)
      (a : (Fin A.m → k) →ₗ[k] (Fin C.m → k)) (b : (Fin A'.m → k) →ₗ[k] (Fin C.m → k)),
      Onto (twLat (AdmClosure.prodLoc T T') θ hθ) C r ∧ KerIs lam r ∧ Function.Bijective (a.coprod b) ∧
      Function.Bijective (f.f.coprod g.f) ∧
      (∀ z ∈ (twLat (AdmClosure.prodLoc T T') θ hθ).L.T, ∃ x ∈ (twLat T θ hθ).L.T, ∃ y ∈ (twLat T' θ hθ).L.T,
        z = f.f x + g.f y) ∧ IsHom A C a ∧ IsHom A' C b ∧
      (∀ (x : ↥(twLat T θ hθ).L.T) (x' : ↥(twLat (AdmClosure.prodLoc T T') θ hθ).L.T),
        (x' : (twLat (AdmClosure.prodLoc T T') θ hθ).V) = f.f x → r x' = a (q x)) ∧
      (∀ (x : ↥(twLat T' θ hθ).L.T) (x' : ↥(twLat (AdmClosure.prodLoc T T') θ hθ).L.T),
        (x' : (twLat (AdmClosure.prodLoc T T') θ hθ).V) = g.f x → r x' = b (q' x)) := by sorry
