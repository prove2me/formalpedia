-- Prove2me | Theorems.hex_ef.hex_66.Thm_Kyprianou_Ch06_WorkerC_continuousMaximumClockUniquenessCore
-- name    : Kyprianou.Ch06.WorkerC.continuousMaximumClockUniquenessCore
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-29T20:20:49.540134+00:00
-- url     : https://prove2.me/theorems/ef665b7d-5c2c-544b-8bb9-4e4e1f4a137b
-- title:
--   Uniqueness of continuous maximum local times (NNReal core): one clock is a positive constant multiple of the other
-- statement:
--   Let $X$ be a real Levy process with $0$ regular for $[0,\infty)$, and let $L$ and $L'$ be two continuous local times at the maximum of $X$ in the sense of Definition 6.1 (nonzero, continuous, adapted, increasing clocks whose Stieltjes support is the closure of the maximum-contact times, satisfying the stopping-time regeneration law). Then there is a constant $c \in \mathbb{R}_{\ge 0}$ with $0 < c$ such that for almost every $\omega$ and every $t \ge 0$, $L'_t(\omega) = c \cdot L_t(\omega)$ as nonnegative reals. This is the $\mathbb{R}_{\ge 0}$-valued core of the uniqueness-up-to-a-positive-factor theorem for continuous maximum local times: the parent theorem follows from it by pushing the identity through the coercion $\mathbb{R}_{\ge 0} \to \mathbb{R}$. The mathematical content is the classical argument (Bertoin, Chapter IV): both Stieltjes measures share the same support, so each clock is flat off the contact set; reading $L'$ along the inverse clock of $L$ gives a subordinator via regeneration at inverse-clock stopping times, and a subordinator trapped between the two clocks must be linear.
-- source:
--   Kyprianou (2006), Chapter 6, Definition 6.1 and the uniqueness of local time at the maximum; Bertoin (1996), Chapter IV. Child core of Kyprianou.Ch06.WorkerC.continuousMaximumClockUniqueness (4a36c7ae-2bfb-51ce-b676-40a1a638769c).

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousMaximumClockUniquenessCore
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    IsRegularFor P X 0 (Set.Ici 0) →
    ∀ L L' : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X L →
      IsContinuousLocalTimeAtMaximum P F X L' →
      ∃ c : NNReal, 0 < c ∧
        ∀ᵐ omega ∂P, ∀ t : NNReal,
          L' t omega = c * L t omega := by
  sorry
