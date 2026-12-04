-- Prove2me | Theorems.hex_ea.hex_68.Thm_stoppedExcursionReferenceFiniteBandPrefixCountLawsV10
-- name    : stoppedExcursionReferenceFiniteBandPrefixCountLawsV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:46:21.337274+00:00
-- url     : https://prove2.me/theorems/ea6839ec-0650-5a59-86bf-91149afdddac
-- title:
--   Surviving excursion and simple Poisson joint prefix counts agree
-- statement:
--   Conditional on surviving to H, all joint counts up to distinct chosen prefix times and on measurable marks bounded away from zero lifetime have the same law as in any simple reference Poisson realization with the recovered excursion intensity. This uses finite intensity on every mark subtest and its verified exponential void law.
-- source:
--   Kyprianou Chapter 6 Theorem 6.15

import Theorems.hex_e7.hex_43.Thm_poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
import Theorems.hex_f8.hex_d7.Thm_simpleMarkedPrefixCountLawsAgreeFromGridOccupanciesV10
import Theorems.hex_73.hex_c3.Thm_stoppedExcursionAndReferencePoissonAgreeOnFiniteGridOccupanciesV9
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open MeasureTheory Set Filter Function Kyprianou.Ch06

theorem stoppedExcursionReferenceFiniteBandPrefixCountLawsV10
    {Ω Ω' J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite J]
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (hPoints : ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
      A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
        excursionLifetimeV2 a.2 ≠ ⊤) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
        {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite))
    (ν : Measure ExcursionMarkV2) [SigmaFinite ν]
    (config' : Ω' → Measure (NNReal × ExcursionMarkV2))
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P'
        ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) config')
    (H : NNReal) (t : J → NNReal) (ht : ∀ j, t j ≤ H)
    (B : J → Set ExcursionMarkV2) (hB : ∀ j, MeasurableSet (B j))
    (δ : NNReal) (hδ : 0 < δ)
    (hBd : ∀ j b, b ∈ B j → (δ : WithTop NNReal) ≤ excursionLifetimeV2 b)
    (hRep : ∀ᵐ w ∂P', ∃ A : Set (NNReal × ExcursionMarkV2), Set.InjOn Prod.fst A ∧
      config' w = Measure.sum (fun a : A => Measure.dirac a.val)) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    (∀ (U : Set ExcursionMarkV2), MeasurableSet U →
      (∀ b ∈ U, (δ : WithTop NNReal) ≤ excursionLifetimeV2 b) →
      ν U ≠ ⊤ ∧ ∀ s : NNReal, Q s {w | config w {a : E | a.1 ≤ s ∧ a.2 ∈ U} = 0} =
        ENNReal.ofReal (Real.exp (-(ν U).toReal*(s:ℝ)))) →
    Measure.map (fun w j => config w (Ioc 0 (t j) ×ˢ B j)) (Q H) =
      Measure.map (fun w j => config' w (Ioc 0 (t j) ×ˢ B j)) P' := by sorry
