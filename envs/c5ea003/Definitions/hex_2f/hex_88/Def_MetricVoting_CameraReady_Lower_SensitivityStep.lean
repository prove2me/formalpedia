-- Prove2me | Definitions.hex_2f.hex_88.Def_MetricVoting_CameraReady_Lower_SensitivityStep
-- name    : MetricVoting_CameraReady_Lower_SensitivityStep
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:31:24.235776+00:00
-- url     : https://prove2.me/theorems/2f88026e-8b05-5ae5-8eb6-7359ed2fea3b
-- title:
--   Winner events and deletion sensitivity
-- statement:
--   Relates changes in the probability of a winner event to transport distance and bounds the effect of group replacements using deletion sensitivity.

import Definitions.hex_71.hex_af.Def_MetricVoting_CameraReady_Statements
import Definitions.hex_09.hex_61.Def_MetricVoting_CameraReady_Lower_PrivacyGroup

set_option autoImplicit false

namespace MetricVoting.CameraReady.Lower

open scoped BigOperators ENNReal

noncomputable section

universe v

variable {C : Type v} [Fintype C] [Nonempty C]

private def eventCoordinate {V : Type} (S : Set C) : V ⊕ C → ℝ :=
  haveI := Classical.propDecidable
  Sum.elim (fun _ => 0) (fun c => if c ∈ S then 1 else -1)

omit [Fintype C] [Nonempty C] in
private theorem eventCoordinate_voterCandidate {V : Type}
    (S : Set C) (i : V) (c : C) :
    dist (eventCoordinate S (Sum.inl i)) (eventCoordinate (V := V) S (Sum.inr c)) = 1 := by
  classical
  by_cases hc : c ∈ S <;> norm_num [eventCoordinate, hc, Real.dist_eq]

private def eventMetric {V : Type} (σ : Profile V C) (S : Set C) :
    ConsistentPseudoMetric σ where
  space := PseudoMetricSpace.induced (eventCoordinate S) inferInstance
  consistent := by
    intro i a b _
    change dist (eventCoordinate S (Sum.inl i)) (eventCoordinate S (Sum.inr a)) ≤
      dist (eventCoordinate S (Sum.inl i)) (eventCoordinate S (Sum.inr b))
    rw [eventCoordinate_voterCandidate, eventCoordinate_voterCandidate]

private theorem eventMetric_opt {V : Type} [Fintype V] [Nonempty V]
    (σ : Profile V C) (S : Set C) : optimalSocialCost (eventMetric σ S) = 1 := by
  obtain ⟨c, hc⟩ := exists_optimalCandidate (eventMetric σ S)
  have hd (i : V) : (eventMetric σ S).voterCandidateDistance i c = 1 :=
    eventCoordinate_voterCandidate S i c
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hcost : candidateSocialCost (eventMetric σ S) c = 1 := by
    simp [candidateSocialCost, hd, hn]
  exact hc.symm.trans hcost

omit [Fintype C] [Nonempty C] in
private theorem eventIndicator_sub_le_half_dist {V : Type} (σ : Profile V C)
    (S : Set C) (a b : C) :
    S.indicator (fun _ : C => (1 : ℝ)) a - S.indicator (fun _ : C => (1 : ℝ)) b ≤
      (eventMetric σ S).candidateDistance a b / 2 := by
  classical
  change S.indicator (fun _ : C => (1 : ℝ)) a - S.indicator (fun _ : C => (1 : ℝ)) b ≤
    dist (eventCoordinate (V := V) S (Sum.inr a)) (eventCoordinate (V := V) S (Sum.inr b)) / 2
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    norm_num [eventCoordinate, ha, hb, Set.indicator_of_mem, Set.indicator_of_notMem, Real.dist_eq]

omit [Nonempty C] in
private theorem eventProbability_difference_le_half_emd {V : Type} (σ : Profile V C)
    (S : Set C) (p q : Lottery C) :
    releasedWinnerProbability p S - releasedWinnerProbability q S ≤
      Transport.candidateEMD (eventMetric σ S) p q / 2 := by
  classical
  letI : PseudoMetricSpace C := Transport.candidatePseudoMetric (eventMetric σ S)
  let f := S.indicator (fun _ : C => (1 : ℝ))
  change releasedWinnerProbability p S - releasedWinnerProbability q S ≤ Transport.emd p q / 2
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  apply le_csInf (Transport.feasibleCosts_nonempty p q)
  rintro _ ⟨π, rfl⟩
  have hp (a : C) : (∑ b : C, Transport.probabilityMass π.joint (a, b)) = Lottery.realMass p a := by
    have ha := congrArg ENNReal.toReal (π.fst_marginal a)
    rw [ENNReal.toReal_sum (fun b _ => π.joint.apply_ne_top (a, b))] at ha
    exact ha
  have hq (b : C) : (∑ a : C, Transport.probabilityMass π.joint (a, b)) = Lottery.realMass q b := by
    have hb := congrArg ENNReal.toReal (π.snd_marginal b)
    rw [ENNReal.toReal_sum (fun a _ => π.joint.apply_ne_top (a, b))] at hb
    exact hb
  have hsum (r : Lottery C) : releasedWinnerProbability r S = ∑ a, Lottery.realMass r a * f a := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ S <;> simp [f, ha]
  have hsum_p : releasedWinnerProbability p S =
      ∑ a, ∑ b, Transport.probabilityMass π.joint (a, b) * f a := by
    rw [hsum]
    simp_rw [← Finset.sum_mul, hp]
  have hsum_q : releasedWinnerProbability q S =
      ∑ a, ∑ b, Transport.probabilityMass π.joint (a, b) * f b := by
    rw [hsum, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hq]
  rw [hsum_p, hsum_q, ← Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← mul_sub]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Transport.probabilityMass_nonneg _ _)
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp
    (eventIndicator_sub_le_half_dist σ S a b)

private theorem event_deletion_bound {n : ℕ} (G : RuleFamily.{0, v} C) (hn : 2 ≤ n)
    (σ : Profile (Fin n) C) (i : Fin n) (S : Set C) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    letI := Sensitivity.finRemainingFintype i
    letI := SensitivityBoundary.remainingVotersNonempty i (by simpa using hn)
    let s := Sensitivity.worstCaseSensitivity G n hn
    s ≠ ⊤ →
      (releasedWinnerProbability (G.outcome σ) S ≤
        releasedWinnerProbability (G.outcome (σ.delete i)) S + s.toReal / 2) ∧
      (releasedWinnerProbability (G.outcome (σ.delete i)) S ≤
        releasedWinnerProbability (G.outcome σ) S + s.toReal / 2) := by
  dsimp only
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  letI := Sensitivity.finRemainingFintype i
  letI := SensitivityBoundary.remainingVotersNonempty i (by simpa using hn)
  intro hs
  let d := eventMetric σ S
  let p := G.outcome σ
  let q := G.outcome (σ.delete i)
  have hopt : optimalSocialCost d = 1 := eventMetric_opt σ S
  have hsup : Sensitivity.finNormalizedDeletionDistance G n hn σ d i ≤
      Sensitivity.worstCaseSensitivity G n hn := by
    unfold Sensitivity.worstCaseSensitivity
    apply le_iSup_of_le σ
    apply le_iSup_of_le ⟨d, by rw [hopt]; norm_num⟩
    exact le_iSup (fun voter => Sensitivity.finNormalizedDeletionDistance G n hn σ d voter) i
  have hreal : Transport.candidateEMD d p q ≤ (Sensitivity.worstCaseSensitivity G n hn).toReal := by
    change extendedRatio (Transport.candidateEMD d p q) (optimalSocialCost d) ≤ _ at hsup
    rw [hopt, extendedRatio_of_pos_denominator zero_lt_one, div_one] at hsup
    exact (ENNReal.ofReal_le_iff_le_toReal hs).mp hsup
  have hsym : Transport.candidateEMD d q p = Transport.candidateEMD d p q := by
    letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
    exact Transport.emd_symm q p
  have h1 := eventProbability_difference_le_half_emd σ S p q
  have h2 := eventProbability_difference_le_half_emd σ S q p
  change _ ≤ Transport.candidateEMD d q p / 2 at h2
  change _ ≤ Transport.candidateEMD d p q / 2 at h1
  rw [hsym] at h2
  constructor <;> linarith

theorem event_replacement_le_sensitivity {n : ℕ} [Nonempty (Fin n)]
    (G : RuleFamily.{0, v} C) (hn : 2 ≤ n) (hs : Sensitivity.worstCaseSensitivity G n hn ≠ ⊤)
    (σ τ : Profile (Fin n) C) (hadj : σ.ReplacementAdjacent τ) (S : Set C) :
    releasedWinnerProbability (G.outcome σ) S ≤ releasedWinnerProbability (G.outcome τ) S +
      (Sensitivity.worstCaseSensitivity G n hn).toReal := by
  obtain ⟨i, _, heq⟩ := hadj
  have hdel : σ.delete i = τ.delete i := by
    funext j
    exact heq j.1 j.2
  have hσ := (event_deletion_bound G hn σ i S hs).1
  have hτ := (event_deletion_bound G hn τ i S hs).2
  rw [hdel] at hσ
  linarith

theorem event_group_replacement_le_sensitivity {n : ℕ} [Nonempty (Fin n)]
    (G : RuleFamily.{0, v} C) (hn : 2 ≤ n) (hs : Sensitivity.worstCaseSensitivity G n hn ≠ ⊤)
    (σ τ : Profile (Fin n) C) (D : Finset (Fin n)) {b : ℕ}
    (hcard : D.card ≤ b) (hsame : ∀ i, i ∉ D → σ i = τ i) (S : Set C) :
    releasedWinnerProbability (G.outcome σ) S ≤
      releasedWinnerProbability (G.outcome τ) S +
        (b : ℝ) * (Sensitivity.worstCaseSensitivity G n hn).toReal := by
  rw [mul_comm (b : ℝ)]
  have h :=
    group_event_bound (RuleFamily.fixed (V := Fin n) G) (t := 1)
      (δ := (Sensitivity.worstCaseSensitivity G n hn).toReal)
      le_rfl ENNReal.toReal_nonneg (by
        intro σ' τ' hadj S'
        simpa using event_replacement_le_sensitivity G hn hs σ' τ' hadj S')
      σ τ D hcard hsame S
  simpa using h

end

end MetricVoting.CameraReady.Lower


