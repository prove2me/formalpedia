-- Prove2me | Definitions.hex_cb.hex_3f.Def_MetricVoting_Privacy_Postprocessing
-- name    : MetricVoting_Privacy_Postprocessing
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:58:58.877481+00:00
-- url     : https://prove2.me/theorems/cb3f6d3e-303b-5c4d-af98-7fce09ff2a52
-- title:
--   Finite post-processing for approximate differential privacy
-- statement:
--   The Gibbs comparison is first proved on the finite list state space.  This
--   module proves, directly from finite sums, that its event-probability bound is
--   preserved by an arbitrary lottery-valued Markov kernel.  In particular, the
--   additive privacy error is not multiplied by the number of states or outputs.

import Definitions.hex_51.hex_26.Def_MetricVoting_Gibbs_Rule
import Definitions.hex_5e.hex_5a.Def_MetricVoting_Gibbs_PrivacyComparison

/-!
# Finite post-processing for approximate differential privacy

The Gibbs comparison is first proved on the finite list state space.  This
module proves, directly from finite sums, that its event-probability bound is
preserved by an arbitrary lottery-valued Markov kernel.  In particular, the
additive privacy error is not multiplied by the number of states or outputs.
-/

set_option autoImplicit false

namespace MetricVoting.Lottery

open scoped BigOperators

noncomputable section

universe u v

/-- Event probabilities commute with a finite lottery mixture. -/
theorem eventProbability_kernelMixture
    {Ω : Type u} {C : Type v} [Fintype Ω] [Fintype C]
    (p : Lottery Ω) (kernel : Ω → Lottery C) (S : Set C) :
    eventProbability (kernelMixture p kernel) S =
      ∑ ω : Ω, realMass p ω * eventProbability (kernel ω) S := by
  rw [eventProbability_eq_expectation_indicator,
    expectation_kernelMixture]
  calc
    expectation p
        (fun ω ↦ expectation (kernel ω) (S.indicator fun _ ↦ 1)) =
        expectation p (fun ω ↦ eventProbability (kernel ω) S) := by
      congr 1
      funext ω
      exact (eventProbability_eq_expectation_indicator (kernel ω) S).symm
    _ = ∑ ω : Ω, realMass p ω * eventProbability (kernel ω) S := rfl

/-- An event-probability comparison between two finite lotteries survives
arbitrary finite randomized post-processing, with the same additive error.

The proof uses the positive set of the signed mass difference
`p - α q`; this is the finite hockey-stick-divergence argument. -/
theorem eventProbability_kernelMixture_le
    {Ω : Type u} {C : Type v} [Fintype Ω] [Fintype C]
    (p q : Lottery Ω) (kernel : Ω → Lottery C)
    (α δ : ℝ)
    (hcompare : ∀ A : Set Ω,
      eventProbability p A ≤ α * eventProbability q A + δ)
    (S : Set C) :
    eventProbability (kernelMixture p kernel) S ≤
      α * eventProbability (kernelMixture q kernel) S + δ := by
  classical
  let f : Ω → ℝ := fun ω ↦ eventProbability (kernel ω) S
  let r : Ω → ℝ := fun ω ↦ realMass p ω - α * realMass q ω
  let A : Set Ω := {ω | 0 < r ω}
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω ↦ eventProbability_nonneg (kernel ω) S
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω ↦ eventProbability_le_one (kernel ω) S
  have hpoint : ∀ ω, r ω * f ω ≤ A.indicator r ω := by
    intro ω
    by_cases hω : ω ∈ A
    · have hr : 0 < r ω := hω
      rw [Set.indicator_of_mem hω]
      exact (mul_le_iff_le_one_right hr).2 (hf1 ω)
    · have hr : r ω ≤ 0 := le_of_not_gt hω
      rw [Set.indicator_of_notMem hω]
      exact mul_nonpos_of_nonpos_of_nonneg hr (hf0 ω)
  have hsum : (∑ ω : Ω, r ω * f ω) ≤
      eventProbability p A - α * eventProbability q A := by
    calc
      (∑ ω : Ω, r ω * f ω) ≤ ∑ ω : Ω, A.indicator r ω :=
        Finset.sum_le_sum fun ω _ ↦ hpoint ω
      _ = eventProbability p A - α * eventProbability q A := by
        unfold eventProbability r
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hω : ω ∈ A
        · simp [Set.indicator_of_mem hω]
        · simp [Set.indicator_of_notMem hω]
  have hA := hcompare A
  rw [eventProbability_kernelMixture, eventProbability_kernelMixture]
  dsimp [f, r] at hsum
  calc
    (∑ ω : Ω, realMass p ω * eventProbability (kernel ω) S) =
        α * (∑ ω : Ω, realMass q ω * eventProbability (kernel ω) S) +
          ∑ ω : Ω,
            (realMass p ω - α * realMass q ω) *
              eventProbability (kernel ω) S := by
      calc
        (∑ ω : Ω, realMass p ω * eventProbability (kernel ω) S) =
            ∑ ω : Ω,
              (α * realMass q ω * eventProbability (kernel ω) S +
                (realMass p ω - α * realMass q ω) *
                  eventProbability (kernel ω) S) := by
            apply Finset.sum_congr rfl
            intro ω _
            ring
        _ = (∑ ω : Ω,
              α * realMass q ω * eventProbability (kernel ω) S) +
              ∑ ω : Ω,
                (realMass p ω - α * realMass q ω) *
                  eventProbability (kernel ω) S := Finset.sum_add_distrib
        _ = α * (∑ ω : Ω,
              realMass q ω * eventProbability (kernel ω) S) +
              ∑ ω : Ω,
                (realMass p ω - α * realMass q ω) *
                  eventProbability (kernel ω) S := by
            rw [Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro ω _
            ring
    _ ≤ α * (∑ ω : Ω, realMass q ω * eventProbability (kernel ω) S) +
          (eventProbability p A - α * eventProbability q A) :=
      add_le_add (le_refl _) hsum
    _ ≤ α * (∑ ω : Ω, realMass q ω * eventProbability (kernel ω) S) + δ := by
      linarith

end

end MetricVoting.Lottery

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal

noncomputable section

universe u

/-- The finite-sum probability used by the Gibbs comparison is the ordinary
event probability of its normalized `PMF`. -/
theorem setProbability_eq_eventProbability_distribution
    {Ω : Type u} [Fintype Ω]
    (η : ℝ) (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤) (S : Set Ω) :
    setProbability η E hfinite S =
      Lottery.eventProbability (distribution η E hfinite) S := by
  classical
  unfold setProbability Lottery.eventProbability Lottery.realMass probability
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : ω ∈ S <;> simp [hω]

end


end MetricVoting.Gibbs


