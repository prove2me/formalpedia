-- Prove2me | Definitions.hex_b2.hex_f0.Def_MetricVoting_Baselines_KempeGuarantees
-- name    : MetricVoting_Baselines_KempeGuarantees
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:59:26.456605+00:00
-- url     : https://prove2.me/theorems/b2f0be1c-a957-5bc8-8937-b9af989d93ca
-- title:
--   Metric and privacy guarantees for Kempe's randomized rule
-- statement:
--   The distortion, sensitivity, and privacy estimates are proved from the finite
--   definitions.

import Definitions.hex_21.hex_24.Def_MetricVoting_Baselines_KempeDistortion

/-!
# Metric and privacy guarantees for Kempe's randomized rule

The distortion, sensitivity, and privacy estimates are proved from the finite
definitions.
-/

set_option autoImplicit false

namespace MetricVoting.Kempe

open scoped BigOperators ENNReal Classical NNReal

noncomputable section

universe u v

/-- Squared plurality after deleting one voter. -/
def squaredDeletionOutcome
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) (hV : 2 ≤ Fintype.card V) : Lottery C :=
  @squaredPlurality {u : V // u ≠ voter} C inferInstance
    (SensitivityBoundary.remainingVotersNonempty voter hV) inferInstance inferInstance
    (sigma.delete voter)

theorem squaredDeletionOutcome_eq
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    squaredDeletionOutcome sigma voter hV = squaredPlurality (sigma.delete voter) := by
  rfl

/-- Kempe's rule after deleting one voter. -/
def deletionOutcome
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (sigma : Profile V C)
    (voter : V) (hV : 2 ≤ Fintype.card V) : Lottery C :=
  @outcome {u : V // u ≠ voter} C inferInstance
    (SensitivityBoundary.remainingVotersNonempty voter hV) inferInstance inferInstance
    hC (sigma.delete voter)

theorem deletionOutcome_eq
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (sigma : Profile V C)
    (voter : V) (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    deletionOutcome hC sigma voter hV = outcome hC (sigma.delete voter) := by
  rfl

/-- P092: the pointwise triangle inequality used before averaging the
fixed-deleted-voter bound in Kempe's sensitivity proof. -/
theorem candidateDistance_top_triangle
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype C] (d : ConsistentPseudoMetric sigma) (a c o : C) :
    d.candidateDistance a c ≤
      d.candidateDistance a o + d.candidateDistance c o := by
  calc
    d.candidateDistance a c ≤
        d.candidateDistance a o + d.candidateDistance o c :=
      d.candidateDistance_triangle a o c
    _ = d.candidateDistance a o + d.candidateDistance c o := by
      rw [d.candidateDistance_comm o c]

theorem expectation_distance_triangle
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype C] (d : ConsistentPseudoMetric sigma)
    (p : Lottery C) (a o : C) :
    Lottery.expectation p (fun c ↦ d.candidateDistance a c) ≤
      d.candidateDistance a o +
        Lottery.expectation p (fun c ↦ d.candidateDistance c o) := by
  calc
    Lottery.expectation p (fun c ↦ d.candidateDistance a c) ≤
        Lottery.expectation p
          (fun c ↦ d.candidateDistance a o + d.candidateDistance o c) := by
      unfold Lottery.expectation
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (d.candidateDistance_triangle a o c)
        (Lottery.realMass_nonneg p c)
    _ = Lottery.expectation p (fun _ ↦ d.candidateDistance a o) +
          Lottery.expectation p (fun c ↦ d.candidateDistance o c) := by
      rw [Lottery.expectation_add]
    _ = d.candidateDistance a o +
          Lottery.expectation p (fun c ↦ d.candidateDistance c o) := by
      rw [Lottery.expectation_const]
      apply congrArg (d.candidateDistance a o + ·)
      unfold Lottery.expectation
      apply Finset.sum_congr rfl
      intro c _
      change Lottery.realMass p c * d.candidateDistance o c =
        Lottery.realMass p c * d.candidateDistance c o
      rw [d.candidateDistance_comm o c]

theorem sum_deleted_top_distance_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (voter : V) (o : C)
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    ∑ u : {u : V // u ≠ voter},
        d.candidateDistance (RandomDictatorship.topChoice sigma u.1) o ≤
      2 * ∑ u : V, d.voterCandidateDistance u o := by
  letI : Nonempty {u : V // u ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  have htop :
      ∑ u : {u : V // u ≠ voter},
          d.candidateDistance (RandomDictatorship.topChoice sigma u.1) o ≤
        ∑ u : {u : V // u ≠ voter},
          2 * d.voterCandidateDistance u.1 o := by
    apply Finset.sum_le_sum
    intro u _
    exact RandomDictatorship.candidateTop_distance_le_two d u.1 o
  have hsub :
      ∑ u : {u : V // u ≠ voter}, d.voterCandidateDistance u.1 o ≤
        ∑ u : V, d.voterCandidateDistance u o := by
    rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun u : V ↦ d.voterCandidateDistance u o) voter]
    exact le_add_of_nonneg_left (d.voterCandidateDistance_nonneg voter o)
  calc
    ∑ u : {u : V // u ≠ voter},
        d.candidateDistance (RandomDictatorship.topChoice sigma u.1) o ≤
      ∑ u : {u : V // u ≠ voter},
        2 * d.voterCandidateDistance u.1 o := htop
    _ = 2 * ∑ u : {u : V // u ≠ voter},
        d.voterCandidateDistance u.1 o := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑ u : V, d.voterCandidateDistance u o := by nlinarith

/-- The deleted squared-plurality lottery has expected distance at most
`2mn/(n-1)` times the original optimum. -/
theorem deleted_squared_expectedDistance_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (voter : V) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d)
    (hV : 2 ≤ Fintype.card V) :
    Lottery.expectation (squaredDeletionOutcome sigma voter hV)
        (fun c ↦ d.candidateDistance c o) ≤
      (2 * (Fintype.card C : ℝ) * (Fintype.card V : ℝ) /
        (Fintype.card V - 1 : ℕ)) * optimalSocialCost d := by
  letI : Nonempty {u : V // u ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  have hExp := squaredPlurality_expectation_le (sigma.delete voter)
    (fun c ↦ d.candidateDistance c o) (fun c ↦ d.candidateDistance_nonneg c o)
  change Lottery.expectation (squaredPlurality (sigma.delete voter))
      (fun c ↦ d.candidateDistance c o) ≤ _
  rw [card_subtype_ne] at hExp
  have hTop := sum_deleted_top_distance_le d voter o hV
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hnm1 : (0 : ℝ) < (Fintype.card V - 1 : ℕ) := by
    exact_mod_cast (show 0 < Fintype.card V - 1 by omega)
  have hsum :
      (∑ u : V, d.voterCandidateDistance u o) =
        (Fintype.card V : ℝ) * optimalSocialCost d := by
    rw [← ho]
    unfold candidateSocialCost
    field_simp
  calc
    Lottery.expectation (squaredPlurality (sigma.delete voter))
        (fun c ↦ d.candidateDistance c o) ≤
      ((Fintype.card C : ℝ) / (Fintype.card V - 1 : ℕ)) *
        ∑ u : {u : V // u ≠ voter},
          d.candidateDistance (RandomDictatorship.topChoice sigma u.1) o := by
      simpa using hExp
    _ ≤ ((Fintype.card C : ℝ) / (Fintype.card V - 1 : ℕ)) *
        (2 * ∑ u : V, d.voterCandidateDistance u o) := by
      exact mul_le_mul_of_nonneg_left hTop (by positivity)
    _ = (2 * (Fintype.card C : ℝ) * (Fintype.card V : ℝ) /
        (Fintype.card V - 1 : ℕ)) * optimalSocialCost d := by
      rw [hsum]
      ring

theorem squared_deletion_emd_le_split
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (voter : V) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d)
    (hV : 2 ≤ Fintype.card V) :
    Transport.candidateEMD d (squaredPlurality sigma)
        (squaredDeletionOutcome sigma voter hV) ≤
      (deletionWeight sigma voter : ℝ) *
        (d.candidateDistance (RandomDictatorship.topChoice sigma voter) o +
          (2 * (Fintype.card C : ℝ) * (Fintype.card V : ℝ) /
            (Fintype.card V - 1 : ℕ)) * optimalSocialCost d) := by
  letI : Nonempty {u : V // u ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  change Transport.candidateEMD d (squaredPlurality sigma)
      (squaredPlurality (sigma.delete voter)) ≤ _
  calc
    Transport.candidateEMD d (squaredPlurality sigma)
        (squaredPlurality (sigma.delete voter)) ≤
      (deletionWeight sigma voter : ℝ) *
        Lottery.expectation (squaredPlurality (sigma.delete voter))
          (fun c ↦ d.candidateDistance
            (RandomDictatorship.topChoice sigma voter) c) :=
      squaredPlurality_deletion_emd_le d voter hV
    _ ≤ (deletionWeight sigma voter : ℝ) *
        (d.candidateDistance (RandomDictatorship.topChoice sigma voter) o +
          Lottery.expectation (squaredPlurality (sigma.delete voter))
            (fun c ↦ d.candidateDistance c o)) := by
      exact mul_le_mul_of_nonneg_left
        (expectation_distance_triangle d _ _ o) (by positivity)
    _ ≤ (deletionWeight sigma voter : ℝ) *
        (d.candidateDistance (RandomDictatorship.topChoice sigma voter) o +
          (2 * (Fintype.card C : ℝ) * (Fintype.card V : ℝ) /
            (Fintype.card V - 1 : ℕ)) * optimalSocialCost d) := by
      have hE :
          Lottery.expectation (squaredPlurality (sigma.delete voter))
              (fun c ↦ d.candidateDistance c o) ≤
            (2 * (Fintype.card C : ℝ) * (Fintype.card V : ℝ) /
              (Fintype.card V - 1 : ℕ)) * optimalSocialCost d := by
        simpa [squaredDeletionOutcome] using
          deleted_squared_expectedDistance_le d voter o ho hV
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) (by positivity)

/-- The manuscript's `12m/n` unnormalized average deletion bound for squared
plurality. -/
theorem squared_average_deletion_unnormalized_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d)
    (hV : 2 ≤ Fintype.card V) :
    (∑ voter : V,
      Transport.candidateEMD d (squaredPlurality sigma)
        (squaredDeletionOutcome sigma voter hV)) /
        (Fintype.card V : ℝ) ≤
      (12 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        optimalSocialCost d := by
  let n : ℝ := Fintype.card V
  let m : ℝ := Fintype.card C
  let B : ℝ :=
    (2 * m * n / (Fintype.card V - 1 : ℕ)) * optimalSocialCost d
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hm : 0 ≤ m := by positivity
  have hnm1 : (0 : ℝ) < (Fintype.card V - 1 : ℕ) := by
    exact_mod_cast (show 0 < Fintype.card V - 1 by omega)
  have hopt : 0 ≤ optimalSocialCost d := optimalSocialCost_nonneg d
  have hcost :
      ∑ voter : V, d.voterCandidateDistance voter o =
        n * optimalSocialCost d := by
    rw [← ho]
    unfold candidateSocialCost
    dsimp [n]
    field_simp
  have hpoint (voter : V) :
      Transport.candidateEMD d (squaredPlurality sigma)
          (squaredDeletionOutcome sigma voter hV) ≤
        (4 * m / n) * d.voterCandidateDistance voter o +
          (deletionWeight sigma voter : ℝ) * B := by
    have hemd := squared_deletion_emd_le_split d voter o ho hV
    have hw := deletionWeight_le_two_card_ratio sigma voter
    have htop := RandomDictatorship.candidateTop_distance_le_two d voter o
    change _ ≤ (4 * m / n) * d.voterCandidateDistance voter o +
      (deletionWeight sigma voter : ℝ) * B
    change _ ≤ _ at hemd
    calc
      Transport.candidateEMD d (squaredPlurality sigma)
          (squaredDeletionOutcome sigma voter hV) ≤
        (deletionWeight sigma voter : ℝ) *
          (d.candidateDistance (RandomDictatorship.topChoice sigma voter) o + B) :=
        hemd
      _ = (deletionWeight sigma voter : ℝ) *
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o +
            (deletionWeight sigma voter : ℝ) * B := by ring
      _ ≤ (4 * m / n) * d.voterCandidateDistance voter o +
            (deletionWeight sigma voter : ℝ) * B := by
        apply add_le_add
        calc
          (deletionWeight sigma voter : ℝ) *
              d.candidateDistance (RandomDictatorship.topChoice sigma voter) o ≤
            (2 * m / n) *
              d.candidateDistance (RandomDictatorship.topChoice sigma voter) o := by
            exact mul_le_mul_of_nonneg_right (by simpa [m, n] using hw)
              (d.candidateDistance_nonneg _ _)
          _ ≤ (4 * m / n) * d.voterCandidateDistance voter o := by
            have hmul := mul_le_mul_of_nonneg_left htop
              (show 0 ≤ 2 * m / n by positivity)
            convert hmul using 1 <;> ring
        · exact le_rfl
  have hsumPoint := Finset.sum_le_sum
    (fun voter (_ : voter ∈ (Finset.univ : Finset V)) ↦ hpoint voter)
  have hwSum := sum_deletionWeight_le_two sigma
  have hB : 0 ≤ B := by dsimp [B, m, n]; positivity
  have hsumBound :
      ∑ voter : V,
        Transport.candidateEMD d (squaredPlurality sigma)
          (squaredDeletionOutcome sigma voter hV) ≤
        4 * m * optimalSocialCost d + 2 * B := by
    calc
      ∑ voter : V,
          Transport.candidateEMD d (squaredPlurality sigma)
            (squaredDeletionOutcome sigma voter hV) ≤
        ∑ voter : V,
          ((4 * m / n) * d.voterCandidateDistance voter o +
            (deletionWeight sigma voter : ℝ) * B) := hsumPoint
      _ = (4 * m / n) *
          (∑ voter : V, d.voterCandidateDistance voter o) +
            (∑ voter : V, (deletionWeight sigma voter : ℝ)) * B := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      _ ≤ (4 * m / n) * (n * optimalSocialCost d) + 2 * B := by
        rw [hcost]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hwSum hB)
      _ = 4 * m * optimalSocialCost d + 2 * B := by field_simp
  calc
    (∑ voter : V,
      Transport.candidateEMD d (squaredPlurality sigma)
        (squaredDeletionOutcome sigma voter hV)) / n ≤
      (4 * m * optimalSocialCost d + 2 * B) / n :=
      (div_le_div_iff_of_pos_right hn).2 hsumBound
    _ ≤ (12 * m / n) * optimalSocialCost d := by
      dsimp [B]
      have hnle : n ≤ 2 * ((Fintype.card V - 1 : ℕ) : ℝ) := by
        have hnleNat : Fintype.card V ≤ 2 * (Fintype.card V - 1) := by omega
        dsimp [n]
        exact_mod_cast hnleNat
      have hratio : n / ((Fintype.card V - 1 : ℕ) : ℝ) ≤ 2 := by
        exact (div_le_iff₀ hnm1).2 hnle
      have hsecond :
          (4 * m * n / ((Fintype.card V - 1 : ℕ) : ℝ)) *
              optimalSocialCost d ≤
            8 * m * optimalSocialCost d := by
        calc
          (4 * m * n / ((Fintype.card V - 1 : ℕ) : ℝ)) *
              optimalSocialCost d =
            (4 * m * optimalSocialCost d) *
              (n / ((Fintype.card V - 1 : ℕ) : ℝ)) := by ring
          _ ≤ (4 * m * optimalSocialCost d) * 2 :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = 8 * m * optimalSocialCost d := by ring
      have hnum :
          4 * m * optimalSocialCost d +
              2 * ((2 * m * n / ((Fintype.card V - 1 : ℕ) : ℝ)) *
                optimalSocialCost d) ≤
            12 * m * optimalSocialCost d := by
        calc
          4 * m * optimalSocialCost d +
              2 * ((2 * m * n / ((Fintype.card V - 1 : ℕ) : ℝ)) *
                optimalSocialCost d) =
            4 * m * optimalSocialCost d +
              (4 * m * n / ((Fintype.card V - 1 : ℕ) : ℝ)) *
                optimalSocialCost d := by ring
          _ ≤ 4 * m * optimalSocialCost d + 8 * m * optimalSocialCost d :=
            add_le_add le_rfl hsecond
          _ = 12 * m * optimalSocialCost d := by ring
      calc
        (4 * m * optimalSocialCost d +
            2 * ((2 * m * n / ((Fintype.card V - 1 : ℕ) : ℝ)) *
              optimalSocialCost d)) / n ≤
          (12 * m * optimalSocialCost d) / n :=
            (div_le_div_iff_of_pos_right hn).2 hnum
        _ = (12 * m / n) * optimalSocialCost d := by ring

/-- Convexity splits Kempe's deletion movement into its two components. -/
theorem deletion_emd_le_components
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (d : ConsistentPseudoMetric sigma)
    (voter : V) (hV : 2 ≤ Fintype.card V) :
    Transport.candidateEMD d (outcome hC sigma)
        (deletionOutcome hC sigma voter hV) ≤
      (componentWeight C : ℝ) *
          Transport.candidateEMD d (squaredPlurality sigma)
            (squaredDeletionOutcome sigma voter hV) +
        ((1 - componentWeight C : ℝ≥0) : ℝ) *
          Transport.candidateEMD d (RandomDictatorship.outcome sigma)
            (RandomDictatorship.deletionOutcome sigma voter hV) := by
  letI : Nonempty {u : V // u ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
  change Transport.emd
      (Transport.mixPMF (componentWeight C) (componentWeight_le_one C hC)
        (squaredPlurality sigma) (RandomDictatorship.outcome sigma))
      (Transport.mixPMF (componentWeight C) (componentWeight_le_one C hC)
        (squaredPlurality (sigma.delete voter))
        (RandomDictatorship.outcome (sigma.delete voter))) ≤ _
  exact Transport.emd_mix_le (componentWeight C) (componentWeight_le_one C hC)
    _ _ _ _

/-- The manuscript's `28/n` unnormalized average deletion bound for Kempe's
mixture. -/
theorem average_deletion_unnormalized_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (d : ConsistentPseudoMetric sigma)
    (o : C) (ho : candidateSocialCost d o = optimalSocialCost d)
    (hV : 2 ≤ Fintype.card V) :
    (∑ voter : V,
      Transport.candidateEMD d (outcome hC sigma)
        (deletionOutcome hC sigma voter hV)) /
        (Fintype.card V : ℝ) ≤
      (28 / (Fintype.card V : ℝ)) * optimalSocialCost d := by
  let n : ℝ := Fintype.card V
  let m : ℝ := Fintype.card C
  let alpha : ℝ := componentWeight C
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have ha0 : 0 ≤ alpha := by dsimp [alpha]; positivity
  have ha1 : alpha ≤ 1 := by
    dsimp [alpha]
    exact_mod_cast componentWeight_le_one C hC
  have hcomp : ((1 - componentWeight C : ℝ≥0) : ℝ) = 1 - alpha := by
    rw [NNReal.coe_sub (componentWeight_le_one C hC)]
    rfl
  have hpoint := Finset.sum_le_sum
    (fun voter (_ : voter ∈ (Finset.univ : Finset V)) ↦
      deletion_emd_le_components hC d voter hV)
  have hsquared := squared_average_deletion_unnormalized_le d o ho hV
  have hrd := RandomDictatorship.average_deletion_unnormalized_le d o ho hV
  have hratio : alpha * m ≤ 2 := by
    have hm1 : (0 : ℝ) < (Fintype.card C - 1 : ℕ) := by
      exact_mod_cast (show 0 < Fintype.card C - 1 by omega)
    have hmle : m ≤ 2 * ((Fintype.card C - 1 : ℕ) : ℝ) := by
      have hmleNat : Fintype.card C ≤ 2 * (Fintype.card C - 1) := by omega
      dsimp [m]
      exact_mod_cast hmleNat
    rw [show alpha = 1 / ((Fintype.card C - 1 : ℕ) : ℝ) by
      dsimp [alpha]
      exact componentWeight_real C hC]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hm1).2 hmle
  have hsum :
      ∑ voter : V,
          Transport.candidateEMD d (outcome hC sigma)
            (deletionOutcome hC sigma voter hV) ≤
        alpha *
            ∑ voter : V,
              Transport.candidateEMD d (squaredPlurality sigma)
                (squaredDeletionOutcome sigma voter hV) +
          (1 - alpha) *
            ∑ voter : V,
              Transport.candidateEMD d (RandomDictatorship.outcome sigma)
                (RandomDictatorship.deletionOutcome sigma voter hV) := by
    calc
      ∑ voter : V,
          Transport.candidateEMD d (outcome hC sigma)
            (deletionOutcome hC sigma voter hV) ≤
        ∑ voter : V,
          ((componentWeight C : ℝ) *
              Transport.candidateEMD d (squaredPlurality sigma)
                (squaredDeletionOutcome sigma voter hV) +
            ((1 - componentWeight C : ℝ≥0) : ℝ) *
              Transport.candidateEMD d (RandomDictatorship.outcome sigma)
                (RandomDictatorship.deletionOutcome sigma voter hV)) := hpoint
      _ = alpha *
            ∑ voter : V,
              Transport.candidateEMD d (squaredPlurality sigma)
                (squaredDeletionOutcome sigma voter hV) +
          (1 - alpha) *
            ∑ voter : V,
              Transport.candidateEMD d (RandomDictatorship.outcome sigma)
                (RandomDictatorship.deletionOutcome sigma voter hV) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcomp]
  have hsquaredSum :
      ∑ voter : V,
          Transport.candidateEMD d (squaredPlurality sigma)
            (squaredDeletionOutcome sigma voter hV) ≤
        (12 * m) * optimalSocialCost d := by
    calc
      ∑ voter : V,
          Transport.candidateEMD d (squaredPlurality sigma)
            (squaredDeletionOutcome sigma voter hV) =
        ((∑ voter : V,
          Transport.candidateEMD d (squaredPlurality sigma)
            (squaredDeletionOutcome sigma voter hV)) / n) * n := by
          field_simp
      _ ≤ ((12 * m / n) * optimalSocialCost d) * n :=
        mul_le_mul_of_nonneg_right (by simpa [n, m] using hsquared) hn.le
      _ = 12 * m * optimalSocialCost d := by field_simp
  have hrdSum :
      ∑ voter : V,
          Transport.candidateEMD d (RandomDictatorship.outcome sigma)
            (RandomDictatorship.deletionOutcome sigma voter hV) ≤
        4 * optimalSocialCost d := by
    calc
      ∑ voter : V,
          Transport.candidateEMD d (RandomDictatorship.outcome sigma)
            (RandomDictatorship.deletionOutcome sigma voter hV) =
        ((∑ voter : V,
          Transport.candidateEMD d (RandomDictatorship.outcome sigma)
            (RandomDictatorship.deletionOutcome sigma voter hV)) / n) * n := by
          field_simp
      _ ≤ ((4 / n) * optimalSocialCost d) * n :=
        mul_le_mul_of_nonneg_right (by simpa [n] using hrd) hn.le
      _ = 4 * optimalSocialCost d := by field_simp
  have hopt : 0 ≤ optimalSocialCost d := optimalSocialCost_nonneg d
  calc
    (∑ voter : V,
      Transport.candidateEMD d (outcome hC sigma)
        (deletionOutcome hC sigma voter hV)) / n ≤
      (alpha *
          ∑ voter : V,
            Transport.candidateEMD d (squaredPlurality sigma)
              (squaredDeletionOutcome sigma voter hV) +
        (1 - alpha) *
          ∑ voter : V,
            Transport.candidateEMD d (RandomDictatorship.outcome sigma)
              (RandomDictatorship.deletionOutcome sigma voter hV)) / n :=
      (div_le_div_iff_of_pos_right hn).2 hsum
    _ ≤ (alpha * (12 * m * optimalSocialCost d) +
        (1 - alpha) * (4 * optimalSocialCost d)) / n := by
      apply (div_le_div_iff_of_pos_right hn).2
      exact add_le_add
        (mul_le_mul_of_nonneg_left hsquaredSum ha0)
        (mul_le_mul_of_nonneg_left hrdSum (sub_nonneg.mpr ha1))
    _ ≤ (28 / n) * optimalSocialCost d := by
      have hleft :
          alpha * (12 * m * optimalSocialCost d) ≤
            24 * optimalSocialCost d := by
        calc
          alpha * (12 * m * optimalSocialCost d) =
              12 * (alpha * m) * optimalSocialCost d := by ring
          _ ≤ 12 * 2 * optimalSocialCost d := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio (by norm_num)) hopt
          _ = 24 * optimalSocialCost d := by ring
      have hright :
          (1 - alpha) * (4 * optimalSocialCost d) ≤
            4 * optimalSocialCost d := by
        have hcoeff : 1 - alpha ≤ 1 := by linarith
        simpa using mul_le_mul_of_nonneg_right hcoeff
          (show 0 ≤ 4 * optimalSocialCost d by positivity)
      have hnum :
          alpha * (12 * m * optimalSocialCost d) +
              (1 - alpha) * (4 * optimalSocialCost d) ≤
            28 * optimalSocialCost d := by
        calc
          alpha * (12 * m * optimalSocialCost d) +
              (1 - alpha) * (4 * optimalSocialCost d) ≤
            24 * optimalSocialCost d + 4 * optimalSocialCost d :=
              add_le_add hleft hright
          _ = 28 * optimalSocialCost d := by ring
      exact calc
        (alpha * (12 * m * optimalSocialCost d) +
            (1 - alpha) * (4 * optimalSocialCost d)) / n ≤
          (28 * optimalSocialCost d) / n :=
            (div_le_div_iff_of_pos_right hn).2 hnum
        _ = (28 / n) * optimalSocialCost d := by ring

/-- Size-fixed average deletion sensitivity of Kempe's rule. -/
def averageSensitivity (C : Type v) [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (n : ℕ) (hn : 2 ≤ n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⨆ sigma : Profile (Fin n) C,
    ⨆ d : {d : ConsistentPseudoMetric sigma // 0 < optimalSocialCost d},
      extendedRatio
        ((∑ voter : Fin n,
          Transport.candidateEMD d.1 (outcome hC sigma)
            (deletionOutcome hC sigma voter (by simpa using hn))) / n)
        (optimalSocialCost d.1)

theorem averageSensitivity_le
    (C : Type v) [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (n : ℕ) (hn : 2 ≤ n) :
    averageSensitivity C hC n hn ≤ ENNReal.ofReal (28 / (n : ℝ)) := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  unfold averageSensitivity
  refine iSup_le fun sigma ↦ ?_
  refine iSup_le fun d ↦ ?_
  obtain ⟨o, ho⟩ := exists_optimalCandidate d.1
  rw [extendedRatio_of_pos_denominator d.2]
  apply ENNReal.ofReal_mono
  apply (div_le_iff₀ d.2).2
  simpa using average_deletion_unnormalized_le hC d.1 o ho (by simpa using hn)

/-! ## Replacement privacy -/

theorem eventProbability_mixPMF
    {A : Type*} [Fintype A]
    (t : ℝ≥0) (ht : t ≤ 1) (p q : Lottery A) (S : Set A) :
    Lottery.eventProbability (Transport.mixPMF t ht p q) S =
      (t : ℝ) * Lottery.eventProbability p S +
        ((1 - t : ℝ≥0) : ℝ) * Lottery.eventProbability q S := by
  classical
  unfold Lottery.eventProbability
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ S
  · simp only [Set.indicator_of_mem ha]
    change Lottery.realMass (Transport.mixPMF t ht p q) a = _
    exact Transport.probabilityMass_mixPMF t ht p q a
  · simp [Set.indicator_of_notMem ha]

theorem eventProbability_le_add_positiveMass
    {A : Type*} [Fintype A] (p q : Lottery A) (S : Set A) :
    Lottery.eventProbability p S ≤ Lottery.eventProbability q S +
      ∑ a : A, max (Lottery.realMass p a - Lottery.realMass q a) 0 := by
  classical
  unfold Lottery.eventProbability
  calc
    (∑ a : A, S.indicator (Lottery.realMass p) a) ≤
        ∑ a : A, (S.indicator (Lottery.realMass q) a +
          max (Lottery.realMass p a - Lottery.realMass q a) 0) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : a ∈ S
      · simp only [Set.indicator_of_mem ha]
        by_cases h : Lottery.realMass q a ≤ Lottery.realMass p a
        · rw [max_eq_left (sub_nonneg.mpr h)]
          linarith
        · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
          linarith
      · simp only [Set.indicator_of_notMem ha, zero_add]
        exact le_max_right _ _
    _ = (∑ a : A, S.indicator (Lottery.realMass q) a) +
        ∑ a : A, max (Lottery.realMass p a - Lottery.realMass q a) 0 := by
      rw [Finset.sum_add_distrib]

theorem sum_positiveMass_eq_half_l1
    {A : Type*} [Fintype A] (p q : Lottery A) :
    ∑ a : A, max (Lottery.realMass p a - Lottery.realMass q a) 0 =
      (1 / 2 : ℝ) *
        ∑ a : A, |Lottery.realMass p a - Lottery.realMass q a| := by
  have hzero :
      ∑ a : A, (Lottery.realMass p a - Lottery.realMass q a) = 0 := by
    rw [Finset.sum_sub_distrib, Lottery.sum_realMass_eq_one,
      Lottery.sum_realMass_eq_one, sub_self]
  have hpoint (a : A) :
      |Lottery.realMass p a - Lottery.realMass q a| =
        2 * max (Lottery.realMass p a - Lottery.realMass q a) 0 -
          (Lottery.realMass p a - Lottery.realMass q a) := by
    by_cases h : 0 ≤ Lottery.realMass p a - Lottery.realMass q a
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · have hle := le_of_not_ge h
      rw [abs_of_nonpos hle, max_eq_right hle]
      ring
  have hsum :
      ∑ a : A, |Lottery.realMass p a - Lottery.realMass q a| =
        2 * ∑ a : A, max (Lottery.realMass p a - Lottery.realMass q a) 0 -
          ∑ a : A, (Lottery.realMass p a - Lottery.realMass q a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact hpoint a
  rw [hsum, hzero]
  ring

theorem replacement_topCount_decomposition
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma tau : Profile V C) (voter : V)
    (hsame : ∀ u, u ≠ voter → sigma u = tau u) (c : C) :
    topCount sigma c =
      (if RandomDictatorship.topChoice sigma voter = c then 1 else 0) +
        topCount (tau.delete voter) c := by
  rw [topCount_delete_decomposition sigma voter c]
  congr 1
  apply congrArg (fun rho : Profile {u : V // u ≠ voter} C ↦ topCount rho c)
  funext u
  exact hsame u.1 u.2

/-- P102, first inequality: removing one occurrence from a count at most
`n` changes its square by at most `2n`. -/
theorem squareCount_decrease_le (N n : ℕ) (hNpos : 1 ≤ N) (hNle : N ≤ n) :
    (N : ℝ) ^ 2 - ((N - 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
  have hNleR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNle
  rw [Nat.cast_sub hNpos]
  norm_num
  nlinarith

/-- P102, second inequality: adding one occurrence to a count strictly below
`n` changes its square by at most `2n`. -/
theorem squareCount_increase_le (N n : ℕ) (hNlt : N < n) :
    (((N + 1 : ℕ) : ℝ) ^ 2 - (N : ℝ) ^ 2) ≤ 2 * (n : ℝ) := by
  have hsuccR : (N : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast (show N + 1 ≤ n by omega)
  push_cast
  nlinarith

theorem sum_abs_squareCount_replacement_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} (hadj : sigma.ReplacementAdjacent tau) :
    ∑ c : C,
        |(topCount sigma c : ℝ) ^ 2 - (topCount tau c : ℝ) ^ 2| ≤
      4 * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨voter, _hdiff, hsame⟩ := hadj
  let a := RandomDictatorship.topChoice sigma voter
  let b := RandomDictatorship.topChoice tau voter
  have hpoint (c : C) :
      |(topCount sigma c : ℝ) ^ 2 - (topCount tau c : ℝ) ^ 2| ≤
        2 * (Fintype.card V : ℝ) *
          ((if a = c then (1 : ℝ) else 0) +
            (if b = c then (1 : ℝ) else 0)) := by
    have hs := replacement_topCount_decomposition sigma tau voter hsame c
    have ht := topCount_delete_decomposition tau voter c
    have hsle : (topCount sigma c : ℝ) ≤ Fintype.card V := by
      exact_mod_cast topCount_le_card sigma c
    have htle : (topCount tau c : ℝ) ≤ Fintype.card V := by
      exact_mod_cast topCount_le_card tau c
    have hs0 : (0 : ℝ) ≤ topCount sigma c := by positivity
    have ht0 : (0 : ℝ) ≤ topCount tau c := by positivity
    by_cases ha : a = c <;> by_cases hb : b = c
    · have heq : topCount sigma c = topCount tau c := by
        have hs' := hs
        have ht' := ht
        simp [a, b, ha, hb] at hs' ht'
        omega
      rw [heq, sub_self, abs_zero]
      positivity
    · have hrel : topCount sigma c = topCount tau c + 1 := by
        have hs' := hs
        have ht' := ht
        simp [a, b, ha, hb] at hs' ht'
        omega
      rw [hrel]
      simp [ha, hb]
      have hx : (0 : ℝ) ≤ topCount tau c := by positivity
      have hsign : 0 ≤ ((topCount tau c : ℝ) + 1) ^ 2 -
          (topCount tau c : ℝ) ^ 2 := by nlinarith
      rw [abs_of_nonneg hsign]
      rw [hrel] at hsle
      norm_num at hsle htle hs0 ht0
      nlinarith
    · have hrel : topCount tau c = topCount sigma c + 1 := by
        have hs' := hs
        have ht' := ht
        simp [a, b, ha, hb] at hs' ht'
        omega
      rw [hrel]
      simp [ha, hb]
      have hsign : (topCount sigma c : ℝ) ^ 2 -
          ((topCount sigma c : ℝ) + 1) ^ 2 ≤ 0 := by nlinarith
      rw [abs_of_nonpos hsign]
      rw [hrel] at htle
      norm_num at hsle htle hs0 ht0
      nlinarith
    · have heq : topCount sigma c = topCount tau c := by
        have hs' := hs
        have ht' := ht
        simp [a, b, ha, hb] at hs' ht'
        omega
      rw [heq, sub_self, abs_zero]
      simp [ha, hb]
  calc
    ∑ c : C,
        |(topCount sigma c : ℝ) ^ 2 - (topCount tau c : ℝ) ^ 2| ≤
      ∑ c : C, 2 * (Fintype.card V : ℝ) *
        ((if a = c then (1 : ℝ) else 0) +
          (if b = c then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum (fun c _ ↦ hpoint c)
    _ = 4 * (Fintype.card V : ℝ) := by
      have haSum : ∑ c : C, (if a = c then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc
          simp [Ne.symm hc]
        · simp
      have hbSum : ∑ c : C, (if b = c then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc
          simp [Ne.symm hc]
        · simp
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        haSum, hbSum]
      ring

theorem abs_squareTotal_sub_le_rawL1
    {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    [Nonempty C] (sigma tau : Profile V C) :
    |(squareTotal sigma : ℝ) - squareTotal tau| ≤
      ∑ c : C,
        |(topCount sigma c : ℝ) ^ 2 - (topCount tau c : ℝ) ^ 2| := by
  have hcast (rho : Profile V C) :
      (squareTotal rho : ℝ) = ∑ c : C, (topCount rho c : ℝ) ^ 2 := by
    unfold squareTotal
    push_cast
    rfl
  rw [hcast sigma, hcast tau, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- P103: replacement changes the raw squared-count vector and its total
square mass by at most `4n`, exactly as in the manuscript display. -/
theorem squareCount_replacement_rawL1_and_total_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} (hadj : sigma.ReplacementAdjacent tau) :
    (∑ c : C,
        |(topCount sigma c : ℝ) ^ 2 - (topCount tau c : ℝ) ^ 2| ≤
      4 * (Fintype.card V : ℝ)) ∧
    |(squareTotal sigma : ℝ) - squareTotal tau| ≤
      4 * (Fintype.card V : ℝ) := by
  have hraw := sum_abs_squareCount_replacement_le hadj
  exact ⟨hraw, (abs_squareTotal_sub_le_rawL1 sigma tau).trans hraw⟩

/-- Manuscript bound on the normalized squared-count vectors. -/
theorem squaredPlurality_l1_replacement_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} (hadj : sigma.ReplacementAdjacent tau) :
    ∑ c : C,
        |Lottery.realMass (squaredPlurality sigma) c -
          Lottery.realMass (squaredPlurality tau) c| ≤
      8 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ) := by
  let S : ℝ := squareTotal sigma
  let T : ℝ := squareTotal tau
  let raw : ℝ := ∑ c : C,
    |(topCount sigma c : ℝ) ^ 2 - (topCount tau c : ℝ) ^ 2|
  have hS : 0 < S := by dsimp [S]; exact_mod_cast squareTotal_pos sigma
  have hT : 0 < T := by dsimp [T]; exact_mod_cast squareTotal_pos tau
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hraw : raw ≤ 4 * (Fintype.card V : ℝ) := by
    exact sum_abs_squareCount_replacement_le hadj
  have hST : |S - T| ≤ raw := by
    exact abs_squareTotal_sub_le_rawL1 sigma tau
  have hpoint (c : C) :
      |(topCount sigma c : ℝ) ^ 2 / S - (topCount tau c : ℝ) ^ 2 / T| ≤
        |(topCount sigma c : ℝ) ^ 2 - (topCount tau c : ℝ) ^ 2| / S +
          (topCount tau c : ℝ) ^ 2 * |T - S| / (S * T) := by
    let x : ℝ := (topCount sigma c : ℝ) ^ 2
    let y : ℝ := (topCount tau c : ℝ) ^ 2
    have hid : x / S - y / T = (x - y) / S + y * (T - S) / (S * T) := by
      field_simp
      ring
    rw [hid]
    calc
      |(x - y) / S + y * (T - S) / (S * T)| ≤
          |(x - y) / S| + |y * (T - S) / (S * T)| := abs_add_le _ _
      _ = |x - y| / S + y * |T - S| / (S * T) := by
        rw [abs_div, abs_of_pos hS, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y),
          abs_mul, abs_of_pos hS, abs_of_pos hT]
    
  simp_rw [realMass_squaredPlurality]
  change (∑ c : C,
      |(topCount sigma c : ℝ) ^ 2 / S -
        (topCount tau c : ℝ) ^ 2 / T|) ≤ _
  have hsumPoint := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset C)) ↦ hpoint c)
  have hfirst :
      (∑ c : C,
        |(topCount sigma c : ℝ) ^ 2 - (topCount tau c : ℝ) ^ 2| / S) =
        raw / S := by
    rw [← Finset.sum_div]
  have hcast : ∑ c : C, (topCount tau c : ℝ) ^ 2 = T := by
    dsimp [T, squareTotal]
    push_cast
    rfl
  have hsecond :
      (∑ c : C, (topCount tau c : ℝ) ^ 2 * |T - S| / (S * T)) =
        T * |T - S| / (S * T) := by
    rw [← Finset.sum_div, ← Finset.sum_mul, hcast]
  calc
    ∑ c : C,
        |(topCount sigma c : ℝ) ^ 2 / S - (topCount tau c : ℝ) ^ 2 / T| ≤
      ∑ c : C,
        (|(topCount sigma c : ℝ) ^ 2 - (topCount tau c : ℝ) ^ 2| / S +
          (topCount tau c : ℝ) ^ 2 * |T - S| / (S * T)) := hsumPoint
    _ = raw / S + T * |T - S| / (S * T) := by
      rw [Finset.sum_add_distrib, hfirst, hsecond]
    _ = (raw + |S - T|) / S := by
      rw [abs_sub_comm]
      field_simp
    _ ≤ (8 * (Fintype.card V : ℝ)) / S := by
      apply (div_le_div_iff_of_pos_right hS).2
      nlinarith
    _ ≤ 8 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ) := by
      rw [div_le_iff₀ hS, div_mul_eq_mul_div, le_div_iff₀ hn]
      have hCauchy := card_sq_le_card_mul_squareTotal sigma
      dsimp [S] at *
      nlinarith

theorem squaredPlurality_positiveMass_replacement_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} (hadj : sigma.ReplacementAdjacent tau) :
    ∑ c : C, max
        (Lottery.realMass (squaredPlurality sigma) c -
          Lottery.realMass (squaredPlurality tau) c) 0 ≤
      4 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ) := by
  rw [sum_positiveMass_eq_half_l1]
  have h := squaredPlurality_l1_replacement_le hadj
  calc
    (1 / 2 : ℝ) *
        ∑ a : C, |Lottery.realMass (squaredPlurality sigma) a -
          Lottery.realMass (squaredPlurality tau) a| ≤
      (1 / 2 : ℝ) *
        (8 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 4 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ) := by ring

theorem squaredPlurality_event_replacement_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} (hadj : sigma.ReplacementAdjacent tau)
    (S : Set C) :
    Lottery.eventProbability (squaredPlurality sigma) S ≤
      Lottery.eventProbability (squaredPlurality tau) S +
        4 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ) := by
  exact (eventProbability_le_add_positiveMass
    (squaredPlurality sigma) (squaredPlurality tau) S).trans
      (add_le_add le_rfl (squaredPlurality_positiveMass_replacement_le hadj))

theorem event_replacement_le_nine_over_n
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C)
    {sigma tau : Profile V C} (hadj : sigma.ReplacementAdjacent tau)
    (S : Set C) :
    Lottery.eventProbability (outcome hC sigma) S ≤
      Lottery.eventProbability (outcome hC tau) S +
        9 / (Fintype.card V : ℝ) := by
  let n : ℝ := Fintype.card V
  let m : ℝ := Fintype.card C
  let alpha : ℝ := componentWeight C
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have ha0 : 0 ≤ alpha := by dsimp [alpha]; positivity
  have ha1 : alpha ≤ 1 := by
    dsimp [alpha]
    exact_mod_cast componentWeight_le_one C hC
  have hcomp : ((1 - componentWeight C : ℝ≥0) : ℝ) = 1 - alpha := by
    rw [NNReal.coe_sub (componentWeight_le_one C hC)]
    rfl
  have hsq := squaredPlurality_event_replacement_le hadj S
  have hrd := (RandomDictatorship.approximateDifferentialPrivacy
    (V := V) (C := C)).2.2 sigma tau hadj S
  simp only [releasedWinnerProbability, Real.exp_zero, one_mul] at hrd
  have hratio : alpha * m ≤ 2 := by
    have hm1 : (0 : ℝ) < (Fintype.card C - 1 : ℕ) := by
      exact_mod_cast (show 0 < Fintype.card C - 1 by omega)
    have hmle : m ≤ 2 * ((Fintype.card C - 1 : ℕ) : ℝ) := by
      have hmleNat : Fintype.card C ≤ 2 * (Fintype.card C - 1) := by omega
      dsimp [m]
      exact_mod_cast hmleNat
    rw [show alpha = 1 / ((Fintype.card C - 1 : ℕ) : ℝ) by
      dsimp [alpha]
      exact componentWeight_real C hC]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hm1).2 hmle
  simp only [outcome]
  rw [eventProbability_mixPMF, eventProbability_mixPMF]
  rw [hcomp]
  change alpha * Lottery.eventProbability (squaredPlurality sigma) S +
      (1 - alpha) * Lottery.eventProbability (RandomDictatorship.outcome sigma) S ≤
    alpha * Lottery.eventProbability (squaredPlurality tau) S +
      (1 - alpha) * Lottery.eventProbability (RandomDictatorship.outcome tau) S + 9 / n
  calc
    alpha * Lottery.eventProbability (squaredPlurality sigma) S +
        (1 - alpha) * Lottery.eventProbability (RandomDictatorship.outcome sigma) S ≤
      alpha * (Lottery.eventProbability (squaredPlurality tau) S + 4 * m / n) +
        (1 - alpha) *
          (Lottery.eventProbability (RandomDictatorship.outcome tau) S + 1 / n) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (by simpa [m, n] using hsq) ha0)
        (mul_le_mul_of_nonneg_left (by simpa [n] using hrd) (sub_nonneg.mpr ha1))
    _ = alpha * Lottery.eventProbability (squaredPlurality tau) S +
        (1 - alpha) * Lottery.eventProbability (RandomDictatorship.outcome tau) S +
          (4 * (alpha * m) + (1 - alpha)) / n := by ring
    _ ≤ alpha * Lottery.eventProbability (squaredPlurality tau) S +
        (1 - alpha) * Lottery.eventProbability (RandomDictatorship.outcome tau) S +
          9 / n := by
      exact add_le_add le_rfl
        ((div_le_div_iff_of_pos_right hn).2 (by nlinarith))

/-- Released-winner replacement privacy with the manuscript cap. -/
theorem approximateDifferentialPrivacy
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) :
    ApproxDifferentiallyPrivate
      (fun sigma : Profile V C ↦ outcome hC sigma) 0
      (min 1 (9 / (Fintype.card V : ℝ))) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · exact le_min (by norm_num) (by positivity)
  · intro sigma tau hadj S
    simp only [releasedWinnerProbability, Real.exp_zero, one_mul]
    by_cases h : 9 / (Fintype.card V : ℝ) ≤ 1
    · rw [min_eq_right h]
      exact event_replacement_le_nine_over_n hC hadj S
    · rw [min_eq_left (le_of_not_ge h)]
      calc
        Lottery.eventProbability (outcome hC sigma) S ≤ 1 :=
          Lottery.eventProbability_le_one _ _
        _ ≤ Lottery.eventProbability (outcome hC tau) S + 1 := by
          exact le_add_of_nonneg_left (Lottery.eventProbability_nonneg _ _)

end

end MetricVoting.Kempe


