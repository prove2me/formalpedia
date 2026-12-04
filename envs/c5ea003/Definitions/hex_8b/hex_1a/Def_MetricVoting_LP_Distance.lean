-- Prove2me | Definitions.hex_8b.hex_1a.Def_MetricVoting_LP_Distance
-- name    : MetricVoting_LP_Distance
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:33:49.671313+00:00
-- url     : https://prove2.me/theorems/8b1a0646-c409-5998-8620-1ef2c3011b9c
-- title:
--   Linear distance matrices
-- statement:
--   The metric programs in `prop:lp-computation` use one real variable for each
--   ordered pair of voters or candidates.  This module packages exactly their
--   linear feasibility constraints and proves that they are equivalent to the
--   manuscript's bundled consistent pseudometrics.

import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric

/-!
# Linear distance matrices

The metric programs in `prop:lp-computation` use one real variable for each
ordered pair of voters or candidates.  This module packages exactly their
linear feasibility constraints and proves that they are equivalent to the
manuscript's bundled consistent pseudometrics.
-/

set_option autoImplicit false

namespace MetricVoting.LP

open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- A point satisfying the homogeneous linear pseudometric and ordinal
constraints for a profile. -/
structure DistancePoint {V : Type u} {C : Type v} (σ : Profile V C) where
  value : (V ⊕ C) → (V ⊕ C) → ℝ
  diagonal : ∀ x, value x x = 0
  symmetric : ∀ x y, value x y = value y x
  nonnegative : ∀ x y, 0 ≤ value x y
  triangle : ∀ x y z, value x z ≤ value x y + value y z
  ordinal : ∀ voter a b, σ.RanksAbove voter a b →
    value (Sum.inl voter) (Sum.inr a) ≤
      value (Sum.inl voter) (Sum.inr b)

namespace DistancePoint

variable {V : Type u} {C : Type v} {σ : Profile V C}

/-- The pseudometric space represented by a feasible distance matrix. -/
@[reducible]
def toPseudoMetricSpace (x : DistancePoint σ) : PseudoMetricSpace (V ⊕ C) where
  dist := x.value
  dist_self := x.diagonal
  dist_comm := x.symmetric
  dist_triangle := x.triangle
  edist a b := ENNReal.ofReal (x.value a b)
  edist_dist _ _ := rfl
  toUniformSpace :=
    UniformSpace.ofDist x.value x.diagonal x.symmetric x.triangle
  uniformity_dist := rfl
  toBornology := Bornology.ofDist x.value x.symmetric x.triangle
  cobounded_sets := rfl

/-- A feasible distance matrix gives a consistent pseudometric. -/
def toConsistentPseudoMetric (x : DistancePoint σ) : ConsistentPseudoMetric σ where
  space := x.toPseudoMetricSpace
  consistent := x.ordinal

@[simp]
theorem toConsistentPseudoMetric_distance (x : DistancePoint σ) (a b : V ⊕ C) :
    x.toConsistentPseudoMetric.distance a b = x.value a b :=
  rfl

/-- Extract the finite matrix underlying a bundled consistent pseudometric. -/
def ofConsistentPseudoMetric (d : ConsistentPseudoMetric σ) : DistancePoint σ where
  value := d.distance
  diagonal := d.distance_self
  symmetric := d.distance_comm
  nonnegative := d.distance_nonneg
  triangle := d.distance_triangle
  ordinal := by
    intro voter a b h
    exact d.ordinal_consistency h

@[simp]
theorem ofConsistentPseudoMetric_value (d : ConsistentPseudoMetric σ)
    (a b : V ⊕ C) :
    (ofConsistentPseudoMetric d).value a b = d.distance a b :=
  rfl

@[simp]
theorem to_of_distance (d : ConsistentPseudoMetric σ) (a b : V ⊕ C) :
    (ofConsistentPseudoMetric d).toConsistentPseudoMetric.distance a b =
      d.distance a b :=
  rfl

@[simp]
theorem candidateSocialCost_to_of
    [Fintype V] [Nonempty V]
    (d : ConsistentPseudoMetric σ) (c : C) :
    candidateSocialCost (ofConsistentPseudoMetric d).toConsistentPseudoMetric c =
      candidateSocialCost d c :=
  rfl

@[simp]
theorem lotterySocialCost_to_of
    [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric σ) (p : Lottery C) :
    lotterySocialCost (ofConsistentPseudoMetric d).toConsistentPseudoMetric p =
      lotterySocialCost d p :=
  rfl

@[simp]
theorem optimalSocialCost_to_of
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) :
    optimalSocialCost (ofConsistentPseudoMetric d).toConsistentPseudoMetric =
      optimalSocialCost d :=
  rfl

/-- Nonnegative scalar multiplication preserves every linear constraint. -/
def scale (r : ℝ) (hr : 0 ≤ r) (x : DistancePoint σ) : DistancePoint σ where
  value a b := r * x.value a b
  diagonal a := by rw [x.diagonal, mul_zero]
  symmetric a b := by rw [x.symmetric]
  nonnegative a b := mul_nonneg hr (x.nonnegative a b)
  triangle a b c := by
    simpa [mul_add] using mul_le_mul_of_nonneg_left (x.triangle a b c) hr
  ordinal voter a b h := mul_le_mul_of_nonneg_left (x.ordinal voter a b h) hr

@[simp]
theorem scale_value (r : ℝ) (hr : 0 ≤ r) (x : DistancePoint σ)
    (a b : V ⊕ C) :
    (x.scale r hr).value a b = r * x.value a b :=
  rfl

@[simp]
theorem voterCandidateDistance_scale
    (r : ℝ) (hr : 0 ≤ r) (x : DistancePoint σ) (voter : V) (c : C) :
    (x.scale r hr).toConsistentPseudoMetric.voterCandidateDistance voter c =
      r * x.toConsistentPseudoMetric.voterCandidateDistance voter c :=
  rfl

theorem candidateSocialCost_scale
    [Fintype V] [Nonempty V]
    (r : ℝ) (hr : 0 ≤ r) (x : DistancePoint σ) (c : C) :
    candidateSocialCost (x.scale r hr).toConsistentPseudoMetric c =
      r * candidateSocialCost x.toConsistentPseudoMetric c := by
  unfold candidateSocialCost
  simp_rw [voterCandidateDistance_scale]
  rw [← Finset.mul_sum]
  ring

theorem lotterySocialCost_scale
    [Fintype V] [Nonempty V] [Fintype C]
    (r : ℝ) (hr : 0 ≤ r) (x : DistancePoint σ) (p : Lottery C) :
    lotterySocialCost (x.scale r hr).toConsistentPseudoMetric p =
      r * lotterySocialCost x.toConsistentPseudoMetric p := by
  unfold lotterySocialCost Lottery.expectation
  simp_rw [candidateSocialCost_scale r hr x]
  calc
    (∑ c, p.realMass c * (r * candidateSocialCost x.toConsistentPseudoMetric c)) =
        ∑ c, r * (p.realMass c *
          candidateSocialCost x.toConsistentPseudoMetric c) := by
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = r * ∑ c, p.realMass c *
        candidateSocialCost x.toConsistentPseudoMetric c := by
      rw [Finset.mul_sum]

theorem optimalSocialCost_scale
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (r : ℝ) (hr : 0 ≤ r) (x : DistancePoint σ) :
    optimalSocialCost (x.scale r hr).toConsistentPseudoMetric =
      r * optimalSocialCost x.toConsistentPseudoMetric := by
  apply le_antisymm
  · obtain ⟨o, ho⟩ :=
      exists_optimalCandidate x.toConsistentPseudoMetric
    calc
      optimalSocialCost (x.scale r hr).toConsistentPseudoMetric ≤
          candidateSocialCost (x.scale r hr).toConsistentPseudoMetric o :=
        optimalSocialCost_le _ o
      _ = r * candidateSocialCost x.toConsistentPseudoMetric o :=
        candidateSocialCost_scale r hr x o
      _ = r * optimalSocialCost x.toConsistentPseudoMetric := by rw [ho]
  · obtain ⟨o, ho⟩ :=
      exists_optimalCandidate (x.scale r hr).toConsistentPseudoMetric
    have hc := optimalSocialCost_le x.toConsistentPseudoMetric o
    rw [candidateSocialCost_scale] at ho
    rw [← ho]
    exact mul_le_mul_of_nonneg_left hc hr

end DistancePoint

/-- Exact number of ordered-pair distance variables. -/
def distanceVariableCount (V : Type u) (C : Type v)
    [Fintype V] [Fintype C] : ℕ :=
  Fintype.card (V ⊕ C) ^ 2

/-- Exact number of ordered triangle inequalities before removing
duplicates. -/
def triangleConstraintCount (V : Type u) (C : Type v)
    [Fintype V] [Fintype C] : ℕ :=
  Fintype.card (V ⊕ C) ^ 3

theorem distanceVariableCount_eq
    (V : Type u) (C : Type v) [Fintype V] [Fintype C] :
    distanceVariableCount V C =
      (Fintype.card V + Fintype.card C) ^ 2 := by
  simp [distanceVariableCount]

theorem triangleConstraintCount_eq
    (V : Type u) (C : Type v) [Fintype V] [Fintype C] :
    triangleConstraintCount V C =
      (Fintype.card V + Fintype.card C) ^ 3 := by
  simp [triangleConstraintCount]

end

end MetricVoting.LP


