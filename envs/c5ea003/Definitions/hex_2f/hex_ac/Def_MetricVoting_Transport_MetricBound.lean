-- Prove2me | Definitions.hex_2f.hex_ac.Def_MetricVoting_Transport_MetricBound
-- name    : MetricVoting_Transport_MetricBound
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:37:26.661696+00:00
-- url     : https://prove2.me/theorems/2fac2919-91b7-5e2c-a445-60d9b91bc7ba
-- title:
--   Transport bounds for metric voting
-- statement:
--   This module connects the generic finite EMD construction to the explicitly
--   bundled candidate pseudometric used by the social-choice development.

import Definitions.hex_73.hex_4e.Def_MetricVoting_Transport_Bounds
import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric

/-!
# Transport bounds for metric voting

This module connects the generic finite EMD construction to the explicitly
bundled candidate pseudometric used by the social-choice development.
-/

set_option autoImplicit false

namespace MetricVoting.Transport

open scoped BigOperators ENNReal Classical

noncomputable section

universe u v

variable {V : Type u} {C : Type v} {σ : Profile V C}

/-- Candidate pseudometric induced by the election pseudometric. -/
@[reducible]
def candidatePseudoMetric (d : ConsistentPseudoMetric σ) : PseudoMetricSpace C :=
  PseudoMetricSpace.induced Sum.inr d.space

/-- EMD using the candidate restriction of an election pseudometric. -/
def candidateEMD [Fintype C] (d : ConsistentPseudoMetric σ)
    (p q : Lottery C) : ℝ :=
  letI : PseudoMetricSpace C := candidatePseudoMetric d
  emd p q

/-- Expected candidate distance to a fixed candidate. -/
def candidateExpectedDistance [Fintype C] (d : ConsistentPseudoMetric σ)
    (p : Lottery C) (o : C) : ℝ :=
  ∑ c : C, Lottery.realMass p c * d.candidateDistance c o

theorem candidateDistance_le_socialCost_add [Fintype V] [Nonempty V]
    (d : ConsistentPseudoMetric σ) (c o : C) :
    d.candidateDistance c o ≤ candidateSocialCost d c + candidateSocialCost d o := by
  have hcard : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hone (w : V) :
      d.candidateDistance c o ≤
        d.voterCandidateDistance w c + d.voterCandidateDistance w o := by
    calc
      d.candidateDistance c o ≤
          d.distance (Sum.inr c) (Sum.inl w) +
            d.distance (Sum.inl w) (Sum.inr o) :=
        d.distance_triangle _ _ _
      _ = d.voterCandidateDistance w c + d.voterCandidateDistance w o := by
        rw [d.distance_comm (Sum.inr c) (Sum.inl w)]
        rfl
  have hsum :
      ∑ _w : V, d.candidateDistance c o ≤
        ∑ w : V,
          (d.voterCandidateDistance w c + d.voterCandidateDistance w o) := by
    exact Finset.sum_le_sum (fun w _ ↦ hone w)
  calc
    d.candidateDistance c o =
        (∑ _w : V, d.candidateDistance c o) / (Fintype.card V : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    _ ≤ (∑ w : V,
          (d.voterCandidateDistance w c + d.voterCandidateDistance w o)) /
          (Fintype.card V : ℝ) :=
      (div_le_div_iff_of_pos_right hcard).2 hsum
    _ = candidateSocialCost d c + candidateSocialCost d o := by
      unfold candidateSocialCost
      rw [Finset.sum_add_distrib]
      ring

theorem candidateExpectedDistance_le [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric σ) (p : Lottery C) (o : C) :
    candidateExpectedDistance d p o ≤
      lotterySocialCost d p + candidateSocialCost d o := by
  unfold candidateExpectedDistance lotterySocialCost Lottery.expectation
  calc
    ∑ c : C, Lottery.realMass p c * d.candidateDistance c o ≤
        ∑ c : C, Lottery.realMass p c *
          (candidateSocialCost d c + candidateSocialCost d o) := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (candidateDistance_le_socialCost_add d c o)
        (Lottery.realMass_nonneg p c)
    _ = (∑ c : C, Lottery.realMass p c * candidateSocialCost d c) +
        candidateSocialCost d o := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, Lottery.sum_realMass_eq_one]
      ring

/-- Transporting two lotteries through a fixed candidate and comparing
candidate distances with voter costs. -/
theorem candidateEMD_le_socialCosts [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric σ) (p q : Lottery C) (o : C) :
    candidateEMD d p q ≤
      lotterySocialCost d p + candidateSocialCost d o +
        (lotterySocialCost d q + candidateSocialCost d o) := by
  letI : PseudoMetricSpace C := candidatePseudoMetric d
  calc
    candidateEMD d p q ≤
        candidateExpectedDistance d p o + candidateExpectedDistance d q o := by
      exact emd_le_through_point p q o
    _ ≤ (lotterySocialCost d p + candidateSocialCost d o) +
          (lotterySocialCost d q + candidateSocialCost d o) :=
      add_le_add (candidateExpectedDistance_le d p o)
        (candidateExpectedDistance_le d q o)

/-- Optimum-specialized form of the transport-through-a-candidate bound. -/
theorem candidateEMD_le_through_optimal [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) (p q : Lottery C) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d) :
    candidateEMD d p q ≤
      lotterySocialCost d p + optimalSocialCost d +
        (lotterySocialCost d q + optimalSocialCost d) := by
  simpa only [ho] using candidateEMD_le_socialCosts d p q o

end

end MetricVoting.Transport


