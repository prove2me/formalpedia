-- Prove2me | Definitions.hex_2d.hex_bb.Def_MetricVoting_FiniteProbability
-- name    : MetricVoting_FiniteProbability
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:08.300483+00:00
-- url     : https://prove2.me/theorems/2dbb4b69-2ffc-5e4d-ac99-f9fb82cbbef5
-- title:
--   Finite probability bridges
-- statement:
--   The manuscript uses lotteries as finite probability mass functions, but most of
--   its costs and privacy inequalities are real-valued finite sums.  This module
--   keeps the `PMF` representation and provides the corresponding real-valued mass,
--   expectation, and event-probability operations.

import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Real
import Mathlib.Probability.Distributions.Uniform

/-!
# Finite probability bridges

The manuscript uses lotteries as finite probability mass functions, but most of
its costs and privacy inequalities are real-valued finite sums.  This module
keeps the `PMF` representation and provides the corresponding real-valued mass,
expectation, and event-probability operations.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal

/-- A lottery is a probability mass function. -/
abbrev Lottery (α : Type*) := PMF α

namespace Lottery

noncomputable section

variable {α : Type*}

/-- The real probability mass of a point. -/
def realMass (p : Lottery α) (a : α) : ℝ :=
  (p a).toReal

@[simp]
theorem realMass_nonneg (p : Lottery α) (a : α) :
    0 ≤ realMass p a := by
  exact ENNReal.toReal_nonneg

theorem realMass_le_one (p : Lottery α) (a : α) :
    realMass p a ≤ 1 := by
  simpa [realMass] using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)

@[simp]
theorem realMass_pure_self (a : α) :
    realMass (PMF.pure a) a = 1 := by
  simp [realMass]

theorem realMass_pure_of_ne {a b : α} (h : b ≠ a) :
    realMass (PMF.pure a) b = 0 := by
  simp [realMass, PMF.pure_apply, h]

theorem realMass_eq_toOuterMeasure_singleton (p : Lottery α) (a : α) :
    realMass p a = (p.toOuterMeasure {a}).toReal := by
  rw [PMF.toOuterMeasure_apply_singleton]
  rfl

theorem sum_realMass_eq_one [Fintype α] (p : Lottery α) :
    ∑ a : α, realMass p a = 1 := by
  calc
    ∑ a : α, realMass p a = (∑ a : α, p a).toReal := by
      symm
      exact ENNReal.toReal_sum (fun a _ha ↦ p.apply_ne_top a)
    _ = 1 := by
      have hp : ∑ a : α, p a = 1 := by
        have htsum := p.tsum_coe
        rw [tsum_fintype] at htsum
        exact htsum
      rw [hp]
      simp

/-- The real expectation of a real-valued function on a finite lottery. -/
def expectation [Fintype α] (p : Lottery α) (f : α → ℝ) : ℝ :=
  ∑ a : α, realMass p a * f a

@[simp]
theorem expectation_one [Fintype α] (p : Lottery α) :
    expectation p (fun _ ↦ 1) = 1 := by
  simpa [expectation] using sum_realMass_eq_one p

theorem expectation_const [Fintype α] (p : Lottery α) (r : ℝ) :
    expectation p (fun _ ↦ r) = r := by
  rw [expectation, ← Finset.sum_mul, sum_realMass_eq_one]
  simp

@[simp]
theorem expectation_pure [Fintype α] (a : α) (f : α → ℝ) :
    expectation (PMF.pure a) f = f a := by
  classical
  unfold expectation realMass
  rw [Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b _hb hba
    simp [PMF.pure_apply, hba]
  · simp

theorem expectation_nonneg [Fintype α] (p : Lottery α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ expectation p f := by
  exact Finset.sum_nonneg (fun a _ha ↦ mul_nonneg (realMass_nonneg p a) (hf a))

theorem expectation_add [Fintype α] (p : Lottery α) (f g : α → ℝ) :
    expectation p (fun a ↦ f a + g a) = expectation p f + expectation p g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]

/-- The probability of an event, expressed as a real-valued finite sum. -/
def eventProbability [Fintype α] (p : Lottery α) (S : Set α) : ℝ :=
  ∑ a : α, S.indicator (realMass p) a

@[simp]
theorem eventProbability_empty [Fintype α] (p : Lottery α) :
    eventProbability p ∅ = 0 := by
  simp [eventProbability]

@[simp]
theorem eventProbability_univ [Fintype α] (p : Lottery α) :
    eventProbability p Set.univ = 1 := by
  simpa [eventProbability] using sum_realMass_eq_one p

theorem eventProbability_nonneg [Fintype α] (p : Lottery α) (S : Set α) :
    0 ≤ eventProbability p S := by
  classical
  unfold eventProbability
  exact Finset.sum_nonneg (fun a _ha ↦ by
    by_cases ha : a ∈ S
    · simp [Set.indicator_of_mem ha, realMass_nonneg p a]
    · simp [Set.indicator_of_notMem ha])

theorem eventProbability_le_one [Fintype α] (p : Lottery α) (S : Set α) :
    eventProbability p S ≤ 1 := by
  classical
  unfold eventProbability
  calc
    ∑ a : α, S.indicator (realMass p) a ≤ ∑ a : α, realMass p a := by
      apply Finset.sum_le_sum
      intro a _ha
      by_cases ha : a ∈ S
      · simp [Set.indicator_of_mem ha]
      · simp [Set.indicator_of_notMem ha, realMass_nonneg p a]
    _ = 1 := sum_realMass_eq_one p

theorem eventProbability_eq_toOuterMeasure [Fintype α]
    (p : Lottery α) (S : Set α) :
    eventProbability p S = (p.toOuterMeasure S).toReal := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  rw [ENNReal.toReal_sum (fun a _ha ↦ by
    by_cases ha : a ∈ S
    · simp [Set.indicator_of_mem ha, p.apply_ne_top a]
    · simp [Set.indicator_of_notMem ha])]
  unfold eventProbability
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases ha : a ∈ S
  · simp [Set.indicator_of_mem ha, realMass]
  · simp [Set.indicator_of_notMem ha]

theorem eventProbability_eq_expectation_indicator [Fintype α]
    (p : Lottery α) (S : Set α) :
    eventProbability p S = expectation p (S.indicator fun _ ↦ 1) := by
  classical
  simp only [eventProbability, expectation]
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases ha : a ∈ S
  · simp [Set.indicator_of_mem ha]
  · simp [Set.indicator_of_notMem ha]

end

end Lottery

end MetricVoting


