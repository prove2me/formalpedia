-- Prove2me | Definitions.hex_c4.hex_01.Def_MetricVoting_Baselines_RandomDictatorship
-- name    : MetricVoting_Baselines_RandomDictatorship
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:20:03.820903+00:00
-- url     : https://prove2.me/theorems/c401adc9-a474-5bb5-8252-2760d5003178
-- title:
--   Random Dictatorship
-- statement:
--   The rule is the push-forward of the uniform voter lottery by each voter's top
--   candidate.  This module starts with the exact event-probability and privacy
--   parts of `prop:rd`.

import Definitions.hex_a6.hex_bf.Def_MetricVoting_SocialChoice_Privacy
import Definitions.hex_b4.hex_0f.Def_MetricVoting_Stability
import Definitions.hex_2f.hex_ac.Def_MetricVoting_Transport_MetricBound
import Definitions.hex_fb.hex_01.Def_MetricVoting_Transport_Mixing
import Definitions.hex_28.hex_f1.Def_MetricVoting_Sensitivity_Boundary

/-!
# Random Dictatorship

The rule is the push-forward of the uniform voter lottery by each voter's top
candidate.  This module starts with the exact event-probability and privacy
parts of `prop:rd`.
-/

set_option autoImplicit false

namespace MetricVoting.RandomDictatorship

open scoped BigOperators ENNReal Classical NNReal

noncomputable section

universe u v

/-- The top candidate of a finite strict linear order. -/
def topCandidate {C : Type v} [Fintype C] [Nonempty C]
    (r : Preference C) : C := by
  letI : LinearOrder C := r
  exact Finset.univ.min' Finset.univ_nonempty

/-- Voter `voter`'s top candidate. -/
def topChoice {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    (σ : Profile V C) (voter : V) : C :=
  topCandidate (σ voter)

/-- The top candidate either equals `c` or is ranked above `c`. -/
theorem topCandidate_eq_or_ranksAbove
    {C : Type v} [Fintype C] [Nonempty C]
    (r : Preference C) (c : C) :
    topCandidate r = c ∨ r.ranksAbove (topCandidate r) c := by
  letI : LinearOrder C := r
  have hle : topCandidate r ≤ c := by
    exact Finset.min'_le (Finset.univ) c (Finset.mem_univ c)
  by_cases h : topCandidate r = c
  · exact Or.inl h
  · exact Or.inr (lt_of_le_of_ne hle h)

/-- Ordinal consistency makes a voter's top candidate weakly closer than
every comparison candidate. -/
theorem voterTop_distance_le
    {V : Type u} {C : Type v} {σ : Profile V C}
    [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) (voter : V) (c : C) :
    d.voterCandidateDistance voter (topChoice σ voter) ≤
      d.voterCandidateDistance voter c := by
  rcases topCandidate_eq_or_ranksAbove (σ voter) c with h | h
  · change d.voterCandidateDistance voter (topCandidate (σ voter)) ≤
      d.voterCandidateDistance voter c
    rw [h]
  · exact d.ordinal_consistency h

/-- The candidate distance from a voter's top choice to `o` is at most twice
that voter's distance to `o`. -/
theorem candidateTop_distance_le_two
    {V : Type u} {C : Type v} {σ : Profile V C}
    [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) (voter : V) (o : C) :
    d.candidateDistance (topChoice σ voter) o ≤
      2 * d.voterCandidateDistance voter o := by
  calc
    d.candidateDistance (topChoice σ voter) o ≤
        d.distance (Sum.inr (topChoice σ voter)) (Sum.inl voter) +
          d.voterCandidateDistance voter o :=
      d.distance_triangle _ _ _
    _ = d.voterCandidateDistance voter (topChoice σ voter) +
          d.voterCandidateDistance voter o := by
      rw [d.distance_comm (Sum.inr (topChoice σ voter)) (Sum.inl voter)]
      rfl
    _ ≤ d.voterCandidateDistance voter o +
          d.voterCandidateDistance voter o :=
      add_le_add (voterTop_distance_le d voter o) le_rfl
    _ = 2 * d.voterCandidateDistance voter o := by ring

/-- Random Dictatorship on fixed finite voter and candidate types. -/
def outcome {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) : Lottery C :=
  PMF.map (topChoice σ) (PMF.uniformOfFintype V)

/-- Event probability under a push-forward of the uniform finite law is a
finite average of event indicators. -/
theorem eventProbability_map_uniform_eq_finiteAverage
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (f : V → C) (S : Set C) :
    Lottery.eventProbability
        (PMF.map f (PMF.uniformOfFintype V)) S =
      finiteAverage (fun voter ↦ if f voter ∈ S then (1 : ℝ) else 0) := by
  classical
  rw [Lottery.eventProbability_eq_toOuterMeasure,
    PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype_apply]
  unfold finiteAverage
  rw [ENNReal.toReal_div]
  simp [Fintype.card_subtype, Finset.sum_boole]

/-- Random Dictatorship event probabilities as voter averages. -/
theorem eventProbability_eq_finiteAverage
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (S : Set C) :
    Lottery.eventProbability (outcome σ) S =
      finiteAverage
        (fun voter ↦ if topChoice σ voter ∈ S then (1 : ℝ) else 0) :=
  eventProbability_map_uniform_eq_finiteAverage (topChoice σ) S

/-- The released winner of Random Dictatorship is `(0,1/n)`-DP under
replacement adjacency. -/
theorem approximateDifferentialPrivacy
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] :
    ApproxDifferentiallyPrivate
      (fun σ : Profile V C ↦ outcome σ) 0 (1 / (Fintype.card V : ℝ)) := by
  refine ⟨by norm_num, by positivity, ?_⟩
  intro σ τ hadj S
  obtain ⟨voter, _hdiff, hsame⟩ := hadj
  let a : V → ℝ := fun u ↦ if topChoice σ u ∈ S then 1 else 0
  let b : V → ℝ := fun u ↦ if topChoice τ u ∈ S then 1 else 0
  have ha : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    by_cases h : topChoice σ u ∈ S <;> simp [a, h]
  have hb : ∀ u, b u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    by_cases h : topChoice τ u ∈ S <;> simp [b, h]
  have hab : ∀ u, u ≠ voter → a u = b u := by
    intro u hu
    unfold a b topChoice
    rw [hsame u hu]
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  have havg := finiteAverage_replacement_le voter a b hcard ha hb hab
  change Lottery.eventProbability (outcome σ) S ≤
    Real.exp 0 * Lottery.eventProbability (outcome τ) S +
      1 / (Fintype.card V : ℝ)
  rw [eventProbability_eq_finiteAverage, eventProbability_eq_finiteAverage]
  change finiteAverage a ≤ Real.exp 0 * finiteAverage b + 1 / (Fintype.card V : ℝ)
  rw [Real.exp_zero, one_mul]
  linarith [le_abs_self (finiteAverage a - finiteAverage b)]

theorem realMass_map_uniform {V C : Type*}
    [Fintype V] [Nonempty V] [Fintype C]
    (f : V → C) (c : C) :
    Lottery.realMass (PMF.map f (PMF.uniformOfFintype V)) c =
      ∑ v : V, if c = f v then 1 / (Fintype.card V : ℝ) else 0 := by
  classical
  unfold Lottery.realMass
  rw [PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro v _
    by_cases h : c = f v
    · simp [h, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    · simp [h]
  · intro v _
    by_cases h : c = f v
    · simp [h]
    · simp [h]

theorem expectation_map_uniform_eq_finiteAverage {V C : Type*}
    [Fintype V] [Nonempty V] [Fintype C]
    (f : V → C) (g : C → ℝ) :
    Lottery.expectation (PMF.map f (PMF.uniformOfFintype V)) g =
      finiteAverage (fun v ↦ g (f v)) := by
  classical
  unfold Lottery.expectation finiteAverage
  simp_rw [realMass_map_uniform]
  calc
    ∑ c : C, (∑ v : V, if c = f v then 1 / (Fintype.card V : ℝ) else 0) * g c =
        ∑ c : C, ∑ v ∈ (Finset.univ : Finset V) with f v = c,
          g c / (Fintype.card V : ℝ) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : f v = c
      · simp [h]
        ring
      · simp [h, Ne.symm h]
    _ = ∑ v : V, g (f v) / (Fintype.card V : ℝ) :=
      Finset.sum_fiberwise' (Finset.univ : Finset V) f
        (fun c ↦ g c / (Fintype.card V : ℝ))
    _ = (∑ v : V, g (f v)) / (Fintype.card V : ℝ) := by
      rw [Finset.sum_div]

theorem lotterySocialCost_outcome_eq_finiteAverage
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) :
    lotterySocialCost d (outcome sigma) =
      finiteAverage (fun i ↦ candidateSocialCost d (topChoice sigma i)) := by
  exact expectation_map_uniform_eq_finiteAverage (topChoice sigma)
    (candidateSocialCost d)

theorem voter_to_other_top_le
    {V C : Type*} {sigma : Profile V C}
    [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (i j : V) (o : C) :
    d.voterCandidateDistance j (topChoice sigma i) ≤
      d.voterCandidateDistance j o + 2 * d.voterCandidateDistance i o := by
  calc
    d.voterCandidateDistance j (topChoice sigma i) ≤
        d.voterCandidateDistance j o +
          d.candidateDistance o (topChoice sigma i) :=
      d.distance_triangle _ _ _
    _ = d.voterCandidateDistance j o +
          d.candidateDistance (topChoice sigma i) o := by
      rw [d.candidateDistance_comm]
    _ ≤ d.voterCandidateDistance j o + 2 * d.voterCandidateDistance i o :=
      add_le_add_right (candidateTop_distance_le_two d i o) _

theorem sum_voterDistance_top_le
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (i : V) (o : C) :
    ∑ j : V, d.voterCandidateDistance j (topChoice sigma i) ≤
      (∑ j : V, d.voterCandidateDistance j o) +
        2 * (Fintype.card V - 1 : ℕ) * d.voterCandidateDistance i o := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun j : V ↦ d.voterCandidateDistance j (topChoice sigma i)) i]
  rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun j : V ↦ d.voterCandidateDistance j o) i]
  have hrest :
      ∑ j : {j : V // j ≠ i}, d.voterCandidateDistance j.1 (topChoice sigma i) ≤
        ∑ j : {j : V // j ≠ i},
          (d.voterCandidateDistance j.1 o + 2 * d.voterCandidateDistance i o) := by
    exact Finset.sum_le_sum (fun j _ ↦ voter_to_other_top_le d i j.1 o)
  calc
    d.voterCandidateDistance i (topChoice sigma i) +
        ∑ j : {j : V // j ≠ i}, d.voterCandidateDistance j.1 (topChoice sigma i) ≤
      d.voterCandidateDistance i o +
        ∑ j : {j : V // j ≠ i},
          (d.voterCandidateDistance j.1 o + 2 * d.voterCandidateDistance i o) :=
      add_le_add (voterTop_distance_le d i o) hrest
    _ = d.voterCandidateDistance i o +
        ∑ j : {j : V // j ≠ i}, d.voterCandidateDistance j.1 o +
        2 * (Fintype.card V - 1 : ℕ) * d.voterCandidateDistance i o := by
      rw [Finset.sum_add_distrib]
      simp [Fintype.card_subtype_compl]
      ring

theorem candidateSocialCost_top_le
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (i : V) (o : C) :
    candidateSocialCost d (topChoice sigma i) ≤
      candidateSocialCost d o +
        (2 * (Fintype.card V - 1 : ℕ) / (Fintype.card V : ℝ)) *
          d.voterCandidateDistance i o := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold candidateSocialCost
  calc
    (∑ j : V, d.voterCandidateDistance j (topChoice sigma i)) /
        (Fintype.card V : ℝ) ≤
      ((∑ j : V, d.voterCandidateDistance j o) +
        2 * (Fintype.card V - 1 : ℕ) * d.voterCandidateDistance i o) /
          (Fintype.card V : ℝ) :=
      (div_le_div_iff_of_pos_right hn).2 (sum_voterDistance_top_le d i o)
    _ = (∑ j : V, d.voterCandidateDistance j o) / (Fintype.card V : ℝ) +
        (2 * (Fintype.card V - 1 : ℕ) / (Fintype.card V : ℝ)) *
          d.voterCandidateDistance i o := by ring

theorem distortion_real_bound
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d) :
    lotterySocialCost d (outcome sigma) ≤
      (3 - 2 / (Fintype.card V : ℝ)) * optimalSocialCost d := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [lotterySocialCost_outcome_eq_finiteAverage]
  unfold finiteAverage
  have hsum := Finset.sum_le_sum
    (fun i (_hi : i ∈ (Finset.univ : Finset V)) ↦ candidateSocialCost_top_le d i o)
  calc
    (∑ i : V, candidateSocialCost d (topChoice sigma i)) /
        (Fintype.card V : ℝ) ≤
      (∑ i : V, (candidateSocialCost d o +
        (2 * (Fintype.card V - 1 : ℕ) / (Fintype.card V : ℝ)) *
          d.voterCandidateDistance i o)) /
        (Fintype.card V : ℝ) :=
      (div_le_div_iff_of_pos_right hn).2 hsum
    _ = (3 - 2 / (Fintype.card V : ℝ)) * optimalSocialCost d := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      rw [← ho]
      unfold candidateSocialCost
      have hn0 : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hn
      have hnNat : 1 ≤ Fintype.card V := Fintype.card_pos
      rw [Nat.cast_sub hnNat]
      norm_num
      field_simp
      ring

theorem distortionRatio_le
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) :
    distortionRatio d (outcome sigma) ≤
      ENNReal.ofReal (3 - 2 / (Fintype.card V : ℝ)) := by
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  have hbound := distortion_real_bound d o ho
  by_cases hopt : optimalSocialCost d = 0
  · have hcost : lotterySocialCost d (outcome sigma) = 0 := by
      apply le_antisymm
      · simpa [hopt] using hbound
      · exact lotterySocialCost_nonneg d (outcome sigma)
    simp [distortionRatio, extendedRatio, hopt, hcost]
  · have hoptpos : 0 < optimalSocialCost d :=
      lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hopt)
    rw [distortionRatio, extendedRatio_of_pos_denominator hoptpos]
    apply ENNReal.ofReal_mono
    exact (div_le_iff₀ hoptpos).2 hbound

theorem ruleDistortion_le
    {V C : Type*}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] :
    ruleDistortion (fun sigma : Profile V C ↦ outcome sigma) ≤
      ENNReal.ofReal (3 - 2 / (Fintype.card V : ℝ)) := by
  unfold ruleDistortion profileDistortion
  refine iSup_le fun sigma ↦ ?_
  refine iSup_le fun d ↦ ?_
  exact distortionRatio_le d

def deletionWeight (V : Type*) [Fintype V] : ℝ≥0 :=
  (Fintype.card V : ℝ≥0)⁻¹

theorem deletionWeight_le_one (V : Type*) [Fintype V] [Nonempty V] :
    deletionWeight V ≤ 1 := by
  rw [deletionWeight, inv_le_one_iff₀]
  exact Or.inr (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V))

theorem mixPMF_self {A : Type*} [Fintype A]
    (t : ℝ≥0) (ht : t ≤ 1) (p : PMF A) :
    Transport.mixPMF t ht p p = p := by
  apply PMF.ext
  intro a
  rw [Transport.mixPMF_apply]
  rw [← add_mul]
  norm_cast
  rw [add_tsub_cancel_of_le ht]
  simp

theorem outcome_deletion_mixture
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (i : V) (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {j : V // j ≠ i} :=
      SensitivityBoundary.remainingVotersNonempty i hV
    outcome sigma = Transport.mixPMF (deletionWeight V) (deletionWeight_le_one V)
      (PMF.pure (topChoice sigma i)) (outcome (sigma.delete i)) := by
  letI : Nonempty {j : V // j ≠ i} :=
    SensitivityBoundary.remainingVotersNonempty i hV
  classical
  apply PMF.ext
  intro c
  apply (ENNReal.toReal_eq_toReal_iff'
    ((outcome sigma).apply_ne_top c)
    ((Transport.mixPMF (deletionWeight V) (deletionWeight_le_one V)
      (PMF.pure (topChoice sigma i)) (outcome (sigma.delete i))).apply_ne_top c)).mp
  change Transport.probabilityMass (outcome sigma) c =
    Transport.probabilityMass (Transport.mixPMF (deletionWeight V) (deletionWeight_le_one V)
      (PMF.pure (topChoice sigma i)) (outcome (sigma.delete i))) c
  rw [Transport.probabilityMass_mixPMF]
  change Lottery.realMass (PMF.map (topChoice sigma) (PMF.uniformOfFintype V)) c =
    (deletionWeight V : ℝ) * Lottery.realMass (PMF.pure (topChoice sigma i)) c +
      (((1 - deletionWeight V : ℝ≥0) : ℝ) *
        Lottery.realMass
          (PMF.map (topChoice (sigma.delete i))
            (PMF.uniformOfFintype {j : V // j ≠ i})) c)
  rw [realMass_map_uniform, realMass_map_uniform]
  change (∑ v : V, if c = topChoice sigma v then 1 / (Fintype.card V : ℝ) else 0) =
    ((deletionWeight V : ℝ) * Lottery.realMass (PMF.pure (topChoice sigma i)) c +
      (((1 - deletionWeight V : ℝ≥0) : ℝ) *
        ∑ v : {j : V // j ≠ i},
          if c = topChoice (sigma.delete i) v then
            1 / (Fintype.card {j : V // j ≠ i} : ℝ) else 0))
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun v : V ↦ if c = topChoice sigma v then
      1 / (Fintype.card V : ℝ) else 0) i]
  rw [card_subtype_ne]
  have hnNat : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hnm1R : (0 : ℝ) < (Fintype.card V - 1 : ℕ) := by
    exact_mod_cast (show 0 < Fintype.card V - 1 by omega)
  have hdiff : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
    linarith
  change (if c = topChoice sigma i then 1 / (Fintype.card V : ℝ) else 0) +
      ∑ v : {j : V // j ≠ i},
        (if c = topChoice sigma v.1 then 1 / (Fintype.card V : ℝ) else 0) = _
  rw [NNReal.coe_sub (deletionWeight_le_one V)]
  simp only [deletionWeight, NNReal.coe_inv, NNReal.coe_natCast]
  rw [Nat.cast_sub hnNat]
  simp_rw [show ∀ v : {j : V // j ≠ i},
    topChoice (sigma.delete i) v = topChoice sigma v.1 from fun _ ↦ rfl]
  have hremaining :
      (∑ v : {j : V // j ≠ i},
        if c = topChoice sigma v.1 then 1 / (Fintype.card V : ℝ) else 0) =
        (1 - (Fintype.card V : ℝ)⁻¹) *
          ∑ v : {j : V // j ≠ i},
            if c = topChoice sigma v.1 then
              1 / ((Fintype.card V : ℝ) - 1) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : c = topChoice sigma v.1
    · simp only [hv, if_pos]
      field_simp [hdiff, ne_of_gt hnR]
    · simp [hv]
  rw [hremaining]
  by_cases hi : c = topChoice sigma i
  · simp [hi]
  · have hpure : Lottery.realMass (PMF.pure (topChoice sigma i)) c = 0 := by
      exact Lottery.realMass_pure_of_ne hi
    simp [hi, hpure]

theorem candidateExpectedDistance_outcome_eq_finiteAverage
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C) :
    Transport.candidateExpectedDistance d (outcome sigma) o =
      finiteAverage (fun i ↦ d.candidateDistance (topChoice sigma i) o) := by
  exact expectation_map_uniform_eq_finiteAverage (topChoice sigma)
    (fun c ↦ d.candidateDistance c o)

theorem deletion_emd_le_pair_average
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (i : V)
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {j : V // j ≠ i} :=
      SensitivityBoundary.remainingVotersNonempty i hV
    Transport.candidateEMD d (outcome sigma) (outcome (sigma.delete i)) ≤
      (1 / (Fintype.card V : ℝ)) *
        finiteAverage (fun j : {j : V // j ≠ i} ↦
          d.candidateDistance (topChoice sigma i) (topChoice sigma j.1)) := by
  letI : Nonempty {j : V // j ≠ i} :=
    SensitivityBoundary.remainingVotersNonempty i hV
  let q : Lottery C := outcome (sigma.delete i)
  let t : ℝ≥0 := deletionWeight V
  have ht : t ≤ 1 := deletionWeight_le_one V
  letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
  change Transport.emd (outcome sigma) q ≤ _
  rw [outcome_deletion_mixture i hV]
  rw [← mixPMF_self t ht q]
  calc
    Transport.emd (Transport.mixPMF t ht (PMF.pure (topChoice sigma i)) q)
        (Transport.mixPMF t ht q q) ≤
      (t : ℝ) * Transport.emd (PMF.pure (topChoice sigma i)) q +
        (((1 - t : ℝ≥0) : ℝ) * Transport.emd q q) :=
      Transport.emd_mix_le t ht _ _ _ _
    _ = (1 / (Fintype.card V : ℝ)) *
        Transport.emd (PMF.pure (topChoice sigma i)) q := by
      rw [Transport.emd_self, mul_zero, add_zero]
      simp [t, deletionWeight, one_div]
    _ ≤ (1 / (Fintype.card V : ℝ)) *
        Transport.candidateExpectedDistance d q (topChoice sigma i) := by
      apply mul_le_mul_of_nonneg_left
      · exact Transport.emd_le_pure_left q (topChoice sigma i)
      · positivity
    _ = (1 / (Fintype.card V : ℝ)) *
        finiteAverage (fun j : {j : V // j ≠ i} ↦
          d.candidateDistance (topChoice sigma i) (topChoice sigma j.1)) := by
      congr 1
      change Transport.candidateExpectedDistance d (outcome (sigma.delete i))
          (topChoice sigma i) = _
      unfold Transport.candidateExpectedDistance
      change Lottery.expectation
        (PMF.map (topChoice (sigma.delete i))
          (PMF.uniformOfFintype {j : V // j ≠ i}))
        (fun c ↦ d.candidateDistance c (topChoice sigma i)) = _
      rw [expectation_map_uniform_eq_finiteAverage]
      apply congrArg finiteAverage
      funext j
      exact d.candidateDistance_comm _ _

/-- Random Dictatorship after deleting one voter, with nonemptiness carried by
the size hypothesis. -/
def deletionOutcome
    {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (i : V) (hV : 2 ≤ Fintype.card V) : Lottery C :=
  @outcome {j : V // j ≠ i} C inferInstance
    (SensitivityBoundary.remainingVotersNonempty i hV) inferInstance inferInstance
    (sigma.delete i)

theorem deletionOutcome_eq
    {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (i : V) (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {j : V // j ≠ i} :=
      SensitivityBoundary.remainingVotersNonempty i hV
    deletionOutcome sigma i hV = outcome (sigma.delete i) := by
  rfl

theorem deletion_emd_le_pair_sum
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (i : V)
    (hV : 2 ≤ Fintype.card V) :
    Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV) ≤
      (1 / (Fintype.card V : ℝ)) *
        ((∑ j : {j : V // j ≠ i},
          d.candidateDistance (topChoice sigma i) (topChoice sigma j.1)) /
            (Fintype.card V - 1 : ℕ)) := by
  letI : Nonempty {j : V // j ≠ i} :=
    SensitivityBoundary.remainingVotersNonempty i hV
  simpa [deletionOutcome, finiteAverage, card_subtype_ne] using
    deletion_emd_le_pair_average d i hV

theorem top_pair_distance_le
    {V C : Type*} {sigma : Profile V C}
    [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (i j : V) (o : C) :
    d.candidateDistance (topChoice sigma i) (topChoice sigma j) ≤
      2 * d.voterCandidateDistance i o +
        2 * d.voterCandidateDistance j o := by
  calc
    d.candidateDistance (topChoice sigma i) (topChoice sigma j) ≤
        d.candidateDistance (topChoice sigma i) o +
          d.candidateDistance o (topChoice sigma j) :=
      d.candidateDistance_triangle _ _ _
    _ = d.candidateDistance (topChoice sigma i) o +
          d.candidateDistance (topChoice sigma j) o := by
      rw [d.candidateDistance_comm o]
    _ ≤ 2 * d.voterCandidateDistance i o +
          2 * d.voterCandidateDistance j o :=
      add_le_add (candidateTop_distance_le_two d i o)
        (candidateTop_distance_le_two d j o)

theorem sum_subtype_ne_eq_sub
    {V : Type*} [Fintype V] (a : V → ℝ) (i : V) :
    ∑ j : {j : V // j ≠ i}, a j.1 = (∑ j : V, a j) - a i := by
  have h := Fintype.sum_eq_add_sum_subtype_ne a i
  linarith

theorem pair_cost_double_sum
    {V : Type*} [Fintype V] [Nonempty V]
    (a : V → ℝ) :
    ∑ i : V, ∑ j : {j : V // j ≠ i}, (2 * a i + 2 * a j.1) =
      4 * (Fintype.card V - 1 : ℕ) * ∑ i : V, a i := by
  classical
  simp_rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  simp_rw [sum_subtype_ne_eq_sub]
  simp only [Finset.sum_const, Finset.card_univ, card_subtype_ne, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [Nat.cast_sub hn]
  ring

theorem average_deletion_unnormalized_le
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d)
    (hV : 2 ≤ Fintype.card V) :
    (∑ i : V,
      Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV)) /
        (Fintype.card V : ℝ) ≤
      (4 / (Fintype.card V : ℝ)) * optimalSocialCost d := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hnm1 : (0 : ℝ) < (Fintype.card V - 1 : ℕ) := by
    exact_mod_cast (show 0 < Fintype.card V - 1 by omega)
  have hsum :
      ∑ i : V,
        Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV) ≤
      ∑ i : V, (1 / (Fintype.card V : ℝ)) *
        ((∑ j : {j : V // j ≠ i},
          (2 * d.voterCandidateDistance i o +
            2 * d.voterCandidateDistance j.1 o)) /
              (Fintype.card V - 1 : ℕ)) := by
    apply Finset.sum_le_sum
    intro i _
    calc
      Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV) ≤
          (1 / (Fintype.card V : ℝ)) *
            ((∑ j : {j : V // j ≠ i},
              d.candidateDistance (topChoice sigma i) (topChoice sigma j.1)) /
                (Fintype.card V - 1 : ℕ)) :=
        deletion_emd_le_pair_sum d i hV
      _ ≤ (1 / (Fintype.card V : ℝ)) *
            ((∑ j : {j : V // j ≠ i},
              (2 * d.voterCandidateDistance i o +
                2 * d.voterCandidateDistance j.1 o)) /
                (Fintype.card V - 1 : ℕ)) := by
        apply mul_le_mul_of_nonneg_left
        · exact (div_le_div_iff_of_pos_right hnm1).2
            (Finset.sum_le_sum (fun j _ ↦ top_pair_distance_le d i j.1 o))
        · positivity
  calc
    (∑ i : V,
      Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV)) /
        (Fintype.card V : ℝ) ≤
      (∑ i : V, (1 / (Fintype.card V : ℝ)) *
        ((∑ j : {j : V // j ≠ i},
          (2 * d.voterCandidateDistance i o +
            2 * d.voterCandidateDistance j.1 o)) /
              (Fintype.card V - 1 : ℕ))) /
        (Fintype.card V : ℝ) :=
      (div_le_div_iff_of_pos_right hn).2 hsum
    _ = (4 / (Fintype.card V : ℝ)) * optimalSocialCost d := by
      rw [← Finset.mul_sum]
      have hdiv :
          (∑ i : V, (∑ j : {j : V // j ≠ i},
            (2 * d.voterCandidateDistance i o +
              2 * d.voterCandidateDistance j.1 o)) /
                (Fintype.card V - 1 : ℕ)) =
            (∑ i : V, ∑ j : {j : V // j ≠ i},
              (2 * d.voterCandidateDistance i o +
                2 * d.voterCandidateDistance j.1 o)) /
              (Fintype.card V - 1 : ℕ) := by
        rw [Finset.sum_div]
      rw [hdiv]
      rw [pair_cost_double_sum]
      rw [← ho]
      unfold candidateSocialCost
      have hnNat : 1 ≤ Fintype.card V := Fintype.card_pos
      have hdiff : (Fintype.card V : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
        linarith
      rw [Nat.cast_sub hnNat]
      field_simp [hdiff, ne_of_gt hn]

theorem average_deletion_normalized_le
    {V C : Type*} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d)
    (hV : 2 ≤ Fintype.card V)
    (hopt : 0 < optimalSocialCost d) :
    (1 / (Fintype.card V : ℝ)) *
        ∑ i : V,
          Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV) /
            optimalSocialCost d ≤
      4 / (Fintype.card V : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hbound := average_deletion_unnormalized_le d o ho hV
  have hdiv :
      (∑ i : V,
        Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV) /
          optimalSocialCost d) =
        (∑ i : V,
          Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV)) /
            optimalSocialCost d := by
    rw [Finset.sum_div]
  rw [hdiv]
  calc
    (1 / (Fintype.card V : ℝ)) *
        ((∑ i : V,
          Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV)) /
            optimalSocialCost d) =
      ((∑ i : V,
          Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma i hV)) /
        (Fintype.card V : ℝ)) / optimalSocialCost d := by ring
    _ ≤ ((4 / (Fintype.card V : ℝ)) * optimalSocialCost d) /
        optimalSocialCost d := (div_le_div_iff_of_pos_right hopt).2 hbound
    _ = 4 / (Fintype.card V : ℝ) := by field_simp

def ruleFamily (C : Type*) : RuleFamily C where
  outcome := fun sigma ↦ outcome sigma

end

end MetricVoting.RandomDictatorship


