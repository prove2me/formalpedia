-- Prove2me | Definitions.hex_21.hex_24.Def_MetricVoting_Baselines_KempeDistortion
-- name    : MetricVoting_Baselines_KempeDistortion
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:48:58.354237+00:00
-- url     : https://prove2.me/theorems/21241c0e-8c47-5143-94d3-09a957a4fc7d
-- title:
--   Distortion of Kempe's randomized rule
-- statement:
--   This module proves the `3 - 2 / m` distortion bound directly from the finite
--   metric-voting definitions.

import Definitions.hex_ea.hex_b7.Def_MetricVoting_Baselines_Kempe

/-!
# Distortion of Kempe's randomized rule

This module proves the `3 - 2 / m` distortion bound directly from the finite
metric-voting definitions.
-/

set_option autoImplicit false

namespace MetricVoting.Kempe

open scoped BigOperators ENNReal Classical NNReal

noncomputable section

universe u v

/-- The contribution to the cost of `o` from voters whose top choice is `c`. -/
def supporterCost
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o c : C) : ℝ :=
  ∑ voter : V,
    if RandomDictatorship.topChoice sigma voter = c then
      d.voterCandidateDistance voter o
    else 0

theorem supporterCost_nonneg
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o c : C) :
    0 ≤ supporterCost d o c := by
  unfold supporterCost
  apply Finset.sum_nonneg
  intro voter _
  split
  · exact d.voterCandidateDistance_nonneg voter o
  · exact le_rfl

theorem sum_supporterCost
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C) :
    ∑ c : C, supporterCost d o c =
      ∑ voter : V, d.voterCandidateDistance voter o := by
  classical
  unfold supporterCost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro voter _
  simp

/-- Random Dictatorship chooses `c` with probability `N_c / n`. -/
theorem realMass_randomDictatorship_eq_topCount_div
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (c : C) :
    Lottery.realMass (RandomDictatorship.outcome sigma) c =
      (topCount sigma c : ℝ) / (Fintype.card V : ℝ) := by
  classical
  change Lottery.realMass
    (PMF.map (RandomDictatorship.topChoice sigma) (PMF.uniformOfFintype V)) c = _
  rw [RandomDictatorship.realMass_map_uniform]
  unfold topCount
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro voter _
  by_cases h : RandomDictatorship.topChoice sigma voter = c
  · simp [h]
  · simp [h, Ne.symm h]

theorem sum_nonSupport_indicator
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (c : C) :
    ∑ voter : V,
        (if RandomDictatorship.topChoice sigma voter = c then (0 : ℝ) else 1) =
      (Fintype.card V : ℝ) - topCount sigma c := by
  classical
  have hsplit (voter : V) :
      (if RandomDictatorship.topChoice sigma voter = c then (0 : ℝ) else 1) =
        1 - (if RandomDictatorship.topChoice sigma voter = c then (1 : ℝ) else 0) := by
    by_cases h : RandomDictatorship.topChoice sigma voter = c <;> simp [h]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  unfold topCount
  push_cast
  rfl

theorem topCount_mul_candidateDistance_le_two_supporterCost
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o c : C) :
    (topCount sigma c : ℝ) * d.candidateDistance c o ≤
      2 * supporterCost d o c := by
  classical
  have hpoint (voter : V) :
      (if RandomDictatorship.topChoice sigma voter = c then (1 : ℝ) else 0) *
          d.candidateDistance c o ≤
        2 * (if RandomDictatorship.topChoice sigma voter = c then
          d.voterCandidateDistance voter o else 0) := by
    by_cases h : RandomDictatorship.topChoice sigma voter = c
    · rw [if_pos h, if_pos h, one_mul]
      rw [← h]
      exact RandomDictatorship.candidateTop_distance_le_two d voter o
    · simp [h]
  unfold topCount supporterCost
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum (fun voter _ ↦ hpoint voter)

theorem sum_voterDistance_candidate_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o c : C) :
    ∑ voter : V, d.voterCandidateDistance voter c ≤
      (∑ voter : V, d.voterCandidateDistance voter o) +
        ((Fintype.card V : ℝ) - topCount sigma c) * d.candidateDistance c o := by
  classical
  have hpoint (voter : V) :
      d.voterCandidateDistance voter c ≤
        d.voterCandidateDistance voter o +
          (if RandomDictatorship.topChoice sigma voter = c then
            0 else d.candidateDistance c o) := by
    by_cases h : RandomDictatorship.topChoice sigma voter = c
    · rw [if_pos h, add_zero, ← h]
      exact RandomDictatorship.voterTop_distance_le d voter o
    · rw [if_neg h]
      calc
        d.voterCandidateDistance voter c ≤
            d.voterCandidateDistance voter o + d.candidateDistance o c :=
          d.distance_triangle _ _ _
        _ = d.voterCandidateDistance voter o + d.candidateDistance c o := by
          rw [d.candidateDistance_comm]
  calc
    ∑ voter : V, d.voterCandidateDistance voter c ≤
        ∑ voter : V,
          (d.voterCandidateDistance voter o +
            (if RandomDictatorship.topChoice sigma voter = c then
              0 else d.candidateDistance c o)) :=
      Finset.sum_le_sum (fun voter _ ↦ hpoint voter)
    _ = (∑ voter : V, d.voterCandidateDistance voter o) +
        ∑ voter : V,
          (if RandomDictatorship.topChoice sigma voter = c then
            0 else d.candidateDistance c o) := by
      rw [Finset.sum_add_distrib]
    _ = (∑ voter : V, d.voterCandidateDistance voter o) +
        ((Fintype.card V : ℝ) - topCount sigma c) * d.candidateDistance c o := by
      congr 1
      calc
        (∑ voter : V,
            if RandomDictatorship.topChoice sigma voter = c then
              0 else d.candidateDistance c o) =
            ∑ voter : V,
              (if RandomDictatorship.topChoice sigma voter = c then
                (0 : ℝ) else 1) * d.candidateDistance c o := by
          apply Finset.sum_congr rfl
          intro voter _
          by_cases h : RandomDictatorship.topChoice sigma voter = c <;> simp [h]
        _ = (∑ voter : V,
              if RandomDictatorship.topChoice sigma voter = c then
                (0 : ℝ) else 1) * d.candidateDistance c o := by
          rw [Finset.sum_mul]
        _ = ((Fintype.card V : ℝ) - topCount sigma c) *
              d.candidateDistance c o := by
          rw [sum_nonSupport_indicator sigma c]

theorem candidateSocialCost_le_supporter
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o c : C)
    (hcount : 0 < topCount sigma c) :
    candidateSocialCost d c ≤ candidateSocialCost d o +
      (2 / (Fintype.card V : ℝ)) *
        (((Fintype.card V : ℝ) - topCount sigma c) / topCount sigma c) *
          supporterCost d o c := by
  let n : ℝ := Fintype.card V
  let N : ℝ := topCount sigma c
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hcount
  have hNle : N ≤ n := by
    dsimp [N, n]
    exact_mod_cast topCount_le_card sigma c
  have hratio : 0 ≤ (n - N) / N := div_nonneg (sub_nonneg.mpr hNle) (le_of_lt hN)
  have hdistance := topCount_mul_candidateDistance_le_two_supporterCost d o c
  have hgap :
      (n - N) * d.candidateDistance c o ≤
        2 * ((n - N) / N) * supporterCost d o c := by
    calc
      (n - N) * d.candidateDistance c o =
          ((n - N) / N) * (N * d.candidateDistance c o) := by
        field_simp [ne_of_gt hN]
      _ ≤ ((n - N) / N) * (2 * supporterCost d o c) := by
        exact mul_le_mul_of_nonneg_left (by simpa [N] using hdistance) hratio
      _ = 2 * ((n - N) / N) * supporterCost d o c := by ring
  have hraw := sum_voterDistance_candidate_le d o c
  have hraw' :
      ∑ voter : V, d.voterCandidateDistance voter c ≤
        (∑ voter : V, d.voterCandidateDistance voter o) +
          2 * ((n - N) / N) * supporterCost d o c := by
    exact hraw.trans (add_le_add_right (by simpa [n, N] using hgap) _)
  unfold candidateSocialCost
  change (∑ voter : V, d.voterCandidateDistance voter c) / n ≤ _
  calc
    (∑ voter : V, d.voterCandidateDistance voter c) / n ≤
        ((∑ voter : V, d.voterCandidateDistance voter o) +
          2 * ((n - N) / N) * supporterCost d o c) / n :=
      (div_le_div_iff_of_pos_right hn).2 hraw'
    _ = (∑ voter : V, d.voterCandidateDistance voter o) / n +
        (2 / n) * ((n - N) / N) * supporterCost d o c := by ring

theorem outcome_realMass_formula
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (sigma : Profile V C) (c : C) :
    Lottery.realMass (outcome hC sigma) c =
      (componentWeight C : ℝ) *
          ((topCount sigma c : ℝ) ^ 2 / (squareTotal sigma : ℝ)) +
        ((1 - componentWeight C : ℝ≥0) : ℝ) *
          ((topCount sigma c : ℝ) / (Fintype.card V : ℝ)) := by
  change Transport.probabilityMass (outcome hC sigma) c = _
  rw [probabilityMass_outcome]
  change (componentWeight C : ℝ) *
        Lottery.realMass (squaredPlurality sigma) c +
      ((1 - componentWeight C : ℝ≥0) : ℝ) *
        Lottery.realMass (RandomDictatorship.outcome sigma) c = _
  rw [realMass_squaredPlurality, realMass_randomDictatorship_eq_topCount_div]

theorem outcome_realMass_eq_zero_of_topCount_eq_zero
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (sigma : Profile V C) (c : C)
    (hzero : topCount sigma c = 0) :
    Lottery.realMass (outcome hC sigma) c = 0 := by
  rw [outcome_realMass_formula hC sigma c, hzero]
  norm_num

theorem coefficient_bound_real
    (m n N S : ℝ) (hm : 2 ≤ m) (hn : 0 < n) (hN : 0 < N)
    (hNle : N ≤ n) (hS : 0 < S) (hcauchy : n ^ 2 ≤ m * S) :
    ((1 / (m - 1)) * (N ^ 2 / S) +
        (1 - 1 / (m - 1)) * (N / n)) * ((n - N) / N) ≤
      1 - 1 / m := by
  have hm1 : 0 < m - 1 := by linarith
  have hm0 : 0 < m := by linarith
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hgap : 0 ≤ n - N := sub_nonneg.mpr hNle
  have hfactor : 0 ≤ N * (n - N) := mul_nonneg (le_of_lt hN) hgap
  have hfrac :
      N * (n - N) / S ≤ m * N * (n - N) / (n ^ 2) := by
    apply (div_le_div_iff₀ hS hn2).2
    have hmul := mul_le_mul_of_nonneg_left hcauchy hfactor
    nlinarith
  calc
    ((1 / (m - 1)) * (N ^ 2 / S) +
        (1 - 1 / (m - 1)) * (N / n)) * ((n - N) / N) =
      (1 / (m - 1)) * (N * (n - N) / S) +
        (1 - 1 / (m - 1)) * ((n - N) / n) := by
      field_simp [ne_of_gt hm1, ne_of_gt hn, ne_of_gt hN, ne_of_gt hS]
    _ ≤ (1 / (m - 1)) * (m * N * (n - N) / (n ^ 2)) +
        (1 - 1 / (m - 1)) * ((n - N) / n) := by
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left hfrac
          (show 0 ≤ (1 / (m - 1) : ℝ) by positivity)) _
    _ ≤ 1 - 1 / m := by
      apply sub_nonneg.mp
      have hid :
          (1 - 1 / m) -
              ((1 / (m - 1)) * (m * N * (n - N) / (n ^ 2)) +
                (1 - 1 / (m - 1)) * ((n - N) / n)) =
            (m * N - n) ^ 2 / (m * (m - 1) * n ^ 2) := by
        field_simp [ne_of_gt hm0, ne_of_gt hm1, ne_of_gt hn]
        ring
      rw [hid]
      positivity

/-- The coefficient attached to the supporters of a candidate is at most
`1 - 1 / m`.  This is the arithmetic core of Kempe's distortion proof. -/
theorem outcome_coefficient_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (sigma : Profile V C) (c : C)
    (hcount : 0 < topCount sigma c) :
    Lottery.realMass (outcome hC sigma) c *
        (((Fintype.card V : ℝ) - topCount sigma c) / topCount sigma c) ≤
      1 - 1 / (Fintype.card C : ℝ) := by
  let m : ℝ := Fintype.card C
  let n : ℝ := Fintype.card V
  let N : ℝ := topCount sigma c
  let S : ℝ := squareTotal sigma
  have hm : 2 ≤ m := by dsimp [m]; exact_mod_cast hC
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hcount
  have hNle : N ≤ n := by
    dsimp [N, n]
    exact_mod_cast topCount_le_card sigma c
  have hS : 0 < S := by
    dsimp [S]
    exact_mod_cast squareTotal_pos sigma
  have hcauchy : n ^ 2 ≤ m * S := by
    simpa [n, m, S] using card_sq_le_card_mul_squareTotal sigma
  have hbound := coefficient_bound_real m n N S hm hn hN hNle hS hcauchy
  rw [outcome_realMass_formula hC sigma c, componentWeight_real C hC,
    NNReal.coe_sub (componentWeight_le_one C hC), componentWeight_real C hC]
  simpa [m, n, N, S, Nat.cast_sub (by omega : 1 ≤ Fintype.card C)] using hbound

/-- Pointwise social-cost bound after multiplying by Kempe's output mass. -/
theorem outcome_mass_mul_candidateSocialCost_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (d : ConsistentPseudoMetric sigma) (o c : C) :
    Lottery.realMass (outcome hC sigma) c * candidateSocialCost d c ≤
      Lottery.realMass (outcome hC sigma) c * candidateSocialCost d o +
        (2 / (Fintype.card V : ℝ)) *
          (1 - 1 / (Fintype.card C : ℝ)) * supporterCost d o c := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hbeta : 0 ≤ 1 - 1 / (Fintype.card C : ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).2
    have hm : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast hC
    linarith
  by_cases hzero : topCount sigma c = 0
  · rw [outcome_realMass_eq_zero_of_topCount_eq_zero hC sigma c hzero]
    simpa only [zero_mul, zero_add] using
      (mul_nonneg
        (mul_nonneg (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hn.le) hbeta)
        (supporterCost_nonneg d o c))
  · have hcount : 0 < topCount sigma c := Nat.pos_of_ne_zero hzero
    have hcost := candidateSocialCost_le_supporter d o c hcount
    have hp : 0 ≤ Lottery.realMass (outcome hC sigma) c :=
      Lottery.realMass_nonneg _ _
    have hmul := mul_le_mul_of_nonneg_left hcost hp
    have hcoef := outcome_coefficient_le hC sigma c hcount
    have hscale :
        0 ≤ (2 / (Fintype.card V : ℝ)) * supporterCost d o c := by
      exact mul_nonneg (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hn.le)
        (supporterCost_nonneg d o c)
    have htail := mul_le_mul_of_nonneg_right hcoef hscale
    calc
      Lottery.realMass (outcome hC sigma) c * candidateSocialCost d c ≤
          Lottery.realMass (outcome hC sigma) c *
            (candidateSocialCost d o +
              (2 / (Fintype.card V : ℝ)) *
                (((Fintype.card V : ℝ) - topCount sigma c) /
                  topCount sigma c) * supporterCost d o c) := hmul
      _ = Lottery.realMass (outcome hC sigma) c * candidateSocialCost d o +
          (Lottery.realMass (outcome hC sigma) c *
            (((Fintype.card V : ℝ) - topCount sigma c) / topCount sigma c)) *
              ((2 / (Fintype.card V : ℝ)) * supporterCost d o c) := by ring
      _ ≤ Lottery.realMass (outcome hC sigma) c * candidateSocialCost d o +
          (1 - 1 / (Fintype.card C : ℝ)) *
            ((2 / (Fintype.card V : ℝ)) * supporterCost d o c) :=
        add_le_add_right htail _
      _ = Lottery.realMass (outcome hC sigma) c * candidateSocialCost d o +
          (2 / (Fintype.card V : ℝ)) *
            (1 - 1 / (Fintype.card C : ℝ)) * supporterCost d o c := by ring

/-- Kempe's lottery has social cost at most `(3 - 2 / m)` times optimum. -/
theorem distortion_real_bound
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (d : ConsistentPseudoMetric sigma) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d) :
    lotterySocialCost d (outcome hC sigma) ≤
      (3 - 2 / (Fintype.card C : ℝ)) * optimalSocialCost d := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card C := by
    have : 0 < Fintype.card C := by omega
    exact_mod_cast this
  have hsupport :
      ∑ c : C, supporterCost d o c =
        (Fintype.card V : ℝ) * candidateSocialCost d o := by
    rw [sum_supporterCost]
    unfold candidateSocialCost
    field_simp [ne_of_gt hn]
  have hsum := Finset.sum_le_sum
    (fun c (_hc : c ∈ (Finset.univ : Finset C)) ↦
      outcome_mass_mul_candidateSocialCost_le hC d o c)
  unfold lotterySocialCost Lottery.expectation
  calc
    (∑ c : C,
        Lottery.realMass (outcome hC sigma) c * candidateSocialCost d c) ≤
      ∑ c : C,
        (Lottery.realMass (outcome hC sigma) c * candidateSocialCost d o +
          (2 / (Fintype.card V : ℝ)) *
            (1 - 1 / (Fintype.card C : ℝ)) * supporterCost d o c) := hsum
    _ = (3 - 2 / (Fintype.card C : ℝ)) * candidateSocialCost d o := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul,
        Lottery.sum_realMass_eq_one, one_mul, ← Finset.mul_sum, hsupport]
      field_simp [ne_of_gt hn, ne_of_gt hm]
      ring
    _ = (3 - 2 / (Fintype.card C : ℝ)) * optimalSocialCost d := by rw [ho]

theorem distortionRatio_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (d : ConsistentPseudoMetric sigma) :
    distortionRatio d (outcome hC sigma) ≤
      ENNReal.ofReal (3 - 2 / (Fintype.card C : ℝ)) := by
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  have hbound := distortion_real_bound hC d o ho
  by_cases hopt : optimalSocialCost d = 0
  · have hcost : lotterySocialCost d (outcome hC sigma) = 0 := by
      apply le_antisymm
      · simpa [hopt] using hbound
      · exact lotterySocialCost_nonneg d (outcome hC sigma)
    simp [distortionRatio, extendedRatio, hopt, hcost]
  · have hoptpos : 0 < optimalSocialCost d :=
      lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hopt)
    rw [distortionRatio, extendedRatio_of_pos_denominator hoptpos]
    apply ENNReal.ofReal_mono
    exact (div_le_iff₀ hoptpos).2 hbound

/-- Kempe's randomized rule has distortion at most `3 - 2 / m`. -/
theorem ruleDistortion_le
    (C : Type v) [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C)
    {V : Type u} [Fintype V] [Nonempty V] :
    ruleDistortion (fun sigma : Profile V C ↦ outcome hC sigma) ≤
      ENNReal.ofReal (3 - 2 / (Fintype.card C : ℝ)) := by
  unfold ruleDistortion profileDistortion
  refine iSup_le fun sigma ↦ ?_
  refine iSup_le fun d ↦ ?_
  exact distortionRatio_le hC d

end

end MetricVoting.Kempe


