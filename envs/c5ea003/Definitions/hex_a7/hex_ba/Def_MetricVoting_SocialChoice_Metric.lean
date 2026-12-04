-- Prove2me | Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric
-- name    : MetricVoting_SocialChoice_Metric
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:28:43.786834+00:00
-- url     : https://prove2.me/theorems/a7ba68e7-934f-558c-968d-2121423b352e
-- title:
--   Consistent pseudometrics and social cost
-- statement:
--   The hidden metric is represented by a pseudometric on the disjoint union of
--   voters and candidates.  Ordinal consistency is kept as data in the bundled
--   `ConsistentPseudoMetric` structure.

import Mathlib.Data.Finset.Max
import Definitions.hex_18.hex_62.Def_MetricVoting_SocialChoice_Basic

/-!
# Consistent pseudometrics and social cost

The hidden metric is represented by a pseudometric on the disjoint union of
voters and candidates.  Ordinal consistency is kept as data in the bundled
`ConsistentPseudoMetric` structure.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal

universe u v

/-- Evaluate the distance belonging to an explicitly supplied pseudometric. -/
def pseudoDistance {X : Type*} (d : PseudoMetricSpace X) (x y : X) : ℝ :=
  @dist X d.toDist x y

/-- Ordinal consistency of a pseudometric with a reported profile. -/
def PseudoMetricConsistent {V : Type u} {C : Type v} (σ : Profile V C)
    (d : PseudoMetricSpace (V ⊕ C)) : Prop :=
  ∀ v a b, σ.RanksAbove v a b →
    pseudoDistance d (Sum.inl v) (Sum.inr a) ≤
      pseudoDistance d (Sum.inl v) (Sum.inr b)

/-- A pseudometric on labeled voters and candidates together with consistency. -/
structure ConsistentPseudoMetric {V : Type u} {C : Type v} (σ : Profile V C) where
  space : PseudoMetricSpace (V ⊕ C)
  consistent : PseudoMetricConsistent σ space

namespace ConsistentPseudoMetric

variable {V : Type u} {C : Type v} {σ : Profile V C}

/-- Distance between two labeled voters or candidates. -/
def distance (d : ConsistentPseudoMetric σ) (x y : V ⊕ C) : ℝ :=
  pseudoDistance d.space x y

/-- Distance from a voter to a candidate. -/
def voterCandidateDistance (d : ConsistentPseudoMetric σ) (v : V) (c : C) : ℝ :=
  d.distance (Sum.inl v) (Sum.inr c)

/-- Distance between two candidates. -/
def candidateDistance (d : ConsistentPseudoMetric σ) (a b : C) : ℝ :=
  d.distance (Sum.inr a) (Sum.inr b)

theorem distance_nonneg (d : ConsistentPseudoMetric σ) (x y : V ⊕ C) :
    0 ≤ d.distance x y := by
  letI : PseudoMetricSpace (V ⊕ C) := d.space
  exact dist_nonneg

@[simp]
theorem distance_self (d : ConsistentPseudoMetric σ) (x : V ⊕ C) :
    d.distance x x = 0 := by
  letI : PseudoMetricSpace (V ⊕ C) := d.space
  exact dist_self x

theorem distance_comm (d : ConsistentPseudoMetric σ) (x y : V ⊕ C) :
    d.distance x y = d.distance y x := by
  letI : PseudoMetricSpace (V ⊕ C) := d.space
  exact dist_comm x y

theorem distance_triangle (d : ConsistentPseudoMetric σ) (x y z : V ⊕ C) :
    d.distance x z ≤ d.distance x y + d.distance y z := by
  letI : PseudoMetricSpace (V ⊕ C) := d.space
  exact dist_triangle x y z

theorem voterCandidateDistance_nonneg (d : ConsistentPseudoMetric σ) (v : V) (c : C) :
    0 ≤ d.voterCandidateDistance v c :=
  d.distance_nonneg _ _

theorem candidateDistance_nonneg (d : ConsistentPseudoMetric σ) (a b : C) :
    0 ≤ d.candidateDistance a b :=
  d.distance_nonneg _ _

@[simp]
theorem candidateDistance_self (d : ConsistentPseudoMetric σ) (a : C) :
    d.candidateDistance a a = 0 :=
  d.distance_self _

theorem candidateDistance_comm (d : ConsistentPseudoMetric σ) (a b : C) :
    d.candidateDistance a b = d.candidateDistance b a :=
  d.distance_comm _ _

theorem candidateDistance_triangle (d : ConsistentPseudoMetric σ) (a b c : C) :
    d.candidateDistance a c ≤ d.candidateDistance a b + d.candidateDistance b c :=
  d.distance_triangle _ _ _

theorem ordinal_consistency (d : ConsistentPseudoMetric σ) {v : V} {a b : C}
    (h : σ.RanksAbove v a b) :
    d.voterCandidateDistance v a ≤ d.voterCandidateDistance v b :=
  d.consistent v a b h

end ConsistentPseudoMetric

noncomputable section

variable {V : Type u} {C : Type v} {σ : Profile V C}

/-- The average social cost of a candidate. -/
def candidateSocialCost [Fintype V] [Nonempty V]
    (d : ConsistentPseudoMetric σ) (c : C) : ℝ :=
  (∑ v : V, d.voterCandidateDistance v c) / (Fintype.card V : ℝ)

theorem candidateSocialCost_nonneg [Fintype V] [Nonempty V]
    (d : ConsistentPseudoMetric σ) (c : C) : 0 ≤ candidateSocialCost d c := by
  apply div_nonneg
  · exact Finset.sum_nonneg (fun v _hv ↦ d.voterCandidateDistance_nonneg v c)
  · exact Nat.cast_nonneg _

/-- The social cost of a lottery, as the expectation of candidate social cost. -/
def lotterySocialCost [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric σ) (p : Lottery C) : ℝ :=
  Lottery.expectation p (candidateSocialCost d)

theorem lotterySocialCost_nonneg [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric σ) (p : Lottery C) : 0 ≤ lotterySocialCost d p := by
  exact Lottery.expectation_nonneg p (candidateSocialCost d)
    (candidateSocialCost_nonneg d)

@[simp]
theorem lotterySocialCost_pure [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric σ) (c : C) :
    lotterySocialCost d (PMF.pure c) = candidateSocialCost d c := by
  simp [lotterySocialCost]

private theorem socialCostImage_nonempty [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (d : ConsistentPseudoMetric σ) :
    (Finset.univ.image (candidateSocialCost d)).Nonempty := by
  obtain ⟨c⟩ := ‹Nonempty C›
  exact ⟨candidateSocialCost d c, Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩⟩

/-- The minimum candidate social cost. -/
def optimalSocialCost [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) : ℝ :=
  (Finset.univ.image (candidateSocialCost d)).min' (socialCostImage_nonempty d)

theorem optimalSocialCost_le [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) (c : C) :
    optimalSocialCost d ≤ candidateSocialCost d c := by
  unfold optimalSocialCost
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩

theorem exists_optimalCandidate [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) :
    ∃ c : C, candidateSocialCost d c = optimalSocialCost d := by
  have hmem :
      (Finset.univ.image (candidateSocialCost d)).min' (socialCostImage_nonempty d) ∈
        Finset.univ.image (candidateSocialCost d) :=
    Finset.min'_mem _ _
  obtain ⟨c, _hc, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨c, by simpa [optimalSocialCost] using heq⟩

theorem optimalSocialCost_nonneg [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (d : ConsistentPseudoMetric σ) :
    0 ≤ optimalSocialCost d := by
  obtain ⟨c, hc⟩ := exists_optimalCandidate d
  rw [← hc]
  exact candidateSocialCost_nonneg d c

/--
The extended nonnegative ratio.  Through `ENNReal` division it has the paper's
conventions `0 / 0 = 0` and `x / 0 = ∞` for positive `x`.
-/
def extendedRatio (numerator denominator : ℝ) : ENNReal :=
  ENNReal.ofReal numerator / ENNReal.ofReal denominator

@[simp]
theorem extendedRatio_zero_zero : extendedRatio 0 0 = 0 := by
  simp [extendedRatio]

theorem extendedRatio_pos_zero {x : ℝ} (hx : 0 < x) :
    extendedRatio x 0 = ⊤ := by
  unfold extendedRatio
  rw [ENNReal.ofReal_zero]
  exact ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hx)

theorem extendedRatio_of_pos_denominator {x y : ℝ} (hy : 0 < y) :
    extendedRatio x y = ENNReal.ofReal (x / y) := by
  rw [extendedRatio]
  exact (ENNReal.ofReal_div_of_pos hy).symm

/-- The distortion ratio of a lottery for one consistent pseudometric. -/
def distortionRatio [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) (p : Lottery C) : ENNReal :=
  extendedRatio (lotterySocialCost d p) (optimalSocialCost d)

/-- Worst-case distortion of a lottery on a fixed reported profile. -/
def profileDistortion [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (p : Lottery C) : ENNReal :=
  ⨆ d : ConsistentPseudoMetric σ, distortionRatio d p

/-- Size-fixed distortion of a voting rule. -/
def ruleDistortion [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : VotingRule V C) : ENNReal :=
  ⨆ σ : Profile V C, profileDistortion σ (F σ)

end

end MetricVoting


