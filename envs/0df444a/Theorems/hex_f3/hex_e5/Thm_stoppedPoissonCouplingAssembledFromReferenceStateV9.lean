-- Prove2me | Theorems.hex_f3.hex_e5.Thm_stoppedPoissonCouplingAssembledFromReferenceStateV9
-- name    : stoppedPoissonCouplingAssembledFromReferenceStateV9
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T12:26:44.652247+00:00
-- url     : https://prove2.me/theorems/f3e56597-1d8f-5f62-a60e-f08a5aecb856
-- title:
--   A reference process realizes the linked stopped-excursion law
-- statement:
--   A verified Poisson reference state with matching stopped-law marginal and exact state geometry gives the required linked coupling.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedPoissonCouplingAssembledFromReferenceStateV9
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure W) [IsProbabilityMeasure P']
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (n : Measure ExcursionMarkV2) [SigmaFinite n] (q : ℝ)
    (hInf : MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤})
    (hRate : n {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤} = ENNReal.ofReal q)
    (N : W → Measure (NNReal × ExcursionMarkV2))
    (hN : Measurable N)
    (hPrm : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P'
      ((Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))).prod n) N)
    (L : W → WithTop NNReal) (J : W → Option ExcursionMarkV2)
    (C : W → Measure (NNReal × ExcursionMarkV2))
    (hL : Measurable L) (hJ : Measurable J) (hC : Measurable C) :
    let E := ExcursionMarkV2
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let f : W → State := fun w => (N w,L w,J w,C w)
    let actual (w : Ω) := (life w,term w,config w)
    (∀ᵐ z ∂Measure.map f P', ∃ A : Set Marked,
      A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
      (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
      z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
      z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
      (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
       else ∃ m : E, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧
         excursionLifetimeV2 m = ⊤ ∧
         ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal))) →
    Measure.map actual P = Measure.map (fun w => (L w,J w,C w)) P' →
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet {z : E | excursionLifetimeV2 z = ⊤} ∧
      n {z : E | excursionLifetimeV2 z = ⊤} = ENNReal.ofReal q ∧
      ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
        @Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 State Marked inferInstance inferInstance Q hQ
          ((Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))).prod n) (fun z => z.1) ∧
        (∀ᵐ z ∂Q, ∃ A : Set Marked,
          A.Countable ∧ (∀ a ∈ A, 0 < a.1) ∧
          (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
          z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
          z.2.2.2 = z.1.restrict {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
          (if z.2.1 = ⊤ then z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
           else ∃ m : E, z.2.2.1 = some m ∧ (z.2.1.untopD 0,m) ∈ A ∧
             excursionLifetimeV2 m = ⊤ ∧
             ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ → z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
        Measure.map actual P = Measure.map (fun z : State => z.2) Q := by sorry
