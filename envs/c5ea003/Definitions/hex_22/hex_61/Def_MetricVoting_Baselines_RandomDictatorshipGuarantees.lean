-- Prove2me | Definitions.hex_22.hex_61.Def_MetricVoting_Baselines_RandomDictatorshipGuarantees
-- name    : MetricVoting_Baselines_RandomDictatorshipGuarantees
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:29:43.446497+00:00
-- url     : https://prove2.me/theorems/2261ebe7-c5b7-512c-bed9-5b7150830ab7
-- title:
--   Size-fixed Random Dictatorship guarantees
-- statement:
--   This module connects the direct distortion and deletion estimates to the
--   size-fixed sensitivity definitions, and supplies the exact two-candidate
--   witness for the worst-case lower bound in `prop:rd`.

import Definitions.hex_c4.hex_01.Def_MetricVoting_Baselines_RandomDictatorship
import Definitions.hex_5e.hex_2b.Def_MetricVoting_LowerBounds_DeterministicSensitivity

/-!
# Size-fixed Random Dictatorship guarantees

This module connects the direct distortion and deletion estimates to the
size-fixed sensitivity definitions, and supplies the exact two-candidate
witness for the worst-case lower bound in `prop:rd`.
-/

set_option autoImplicit false

namespace MetricVoting.RandomDictatorship

open scoped BigOperators ENNReal Classical NNReal

noncomputable section

theorem topCandidate_reverseBoolOrder :
    topCandidate TwoCandidate.reverseBoolOrder = true := by
  rcases topCandidate_eq_or_ranksAbove TwoCandidate.reverseBoolOrder true with h | h
  · exact h
  · cases htop : topCandidate TwoCandidate.reverseBoolOrder with
    | false =>
        rw [htop] at h
        exact ((show ¬ @LT.lt Bool TwoCandidate.reverseBoolOrder.toLT false true by
          decide) h).elim
    | true => exact htop

theorem topCandidate_standardBoolOrder :
    topCandidate (inferInstance : LinearOrder Bool) = false := by
  rcases topCandidate_eq_or_ranksAbove (inferInstance : LinearOrder Bool) false with h | h
  · exact h
  · cases htop : topCandidate (inferInstance : LinearOrder Bool) with
    | false => exact htop
    | true =>
        rw [htop] at h
        exact ((show ¬ @LT.lt Bool (inferInstance : LinearOrder Bool).toLT true false by
          decide) h).elim

theorem topChoice_chainProfile
    (n : ℕ) (t : Fin (n + 1)) (v : Fin n) :
    topChoice (TwoCandidate.chainProfile n t) v =
      if v.val < t.val then true else false := by
  by_cases h : v.val < t.val
  · simp [topChoice, TwoCandidate.chainProfile, h, topCandidate_reverseBoolOrder]
  · simp [topChoice, TwoCandidate.chainProfile, h, topCandidate_standardBoolOrder]

def oneThreshold (n : ℕ) (hn : 0 < n) : Fin (n + 1) :=
  ⟨1, by omega⟩

def firstVoter (n : ℕ) (hn : 0 < n) : Fin n := ⟨0, hn⟩

theorem realMass_outcome_chainProfile_true
    (n : ℕ) [Nonempty (Fin n)] (t : Fin (n + 1)) :
    Lottery.realMass (outcome (TwoCandidate.chainProfile n t)) true =
      (t.val : ℝ) / n := by
  change Lottery.realMass
    (PMF.map (topChoice (TwoCandidate.chainProfile n t))
      (PMF.uniformOfFintype (Fin n))) true = _
  rw [realMass_map_uniform]
  rw [show Fintype.card (Fin n) = n by simp]
  have hsummand (v : Fin n) :
      @ite ℝ (true = topChoice (TwoCandidate.chainProfile n t) v)
        (Classical.propDecidable _) (1 / (n : ℝ)) 0 =
      (if v.val < t.val then (1 : ℝ) else 0) / n := by
    rw [topChoice_chainProfile]
    by_cases h : v.val < t.val <;> simp [h]
  rw [← DeterministicSensitivity.sum_below_threshold n t]
  have hdiv :
      (∑ v : Fin n, (if v.val < t.val then (1 : ℝ) else 0) / n) =
        (∑ v : Fin n, if v.val < t.val then (1 : ℝ) else 0) / n := by
    rw [Finset.sum_div]
  rw [← hdiv]
  exact Finset.sum_congr rfl (fun v _ ↦ hsummand v)

theorem realMass_deletionOutcome_chainProfile_true_eq_zero
    (n : ℕ) [Nonempty (Fin n)] (t : Fin (n + 1)) (voter : Fin n)
    (hV : 2 ≤ Fintype.card (Fin n)) (ht : t.val = 1) (hvoter : voter.val = 0) :
    Lottery.realMass
      (deletionOutcome (TwoCandidate.chainProfile n t) voter hV) true = 0 := by
  letI : Nonempty {v : Fin n // v ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  rw [deletionOutcome_eq]
  unfold outcome
  unfold Lottery.realMass
  rw [PMF.map_apply]
  rw [ENNReal.toReal_eq_zero_iff]
  left
  rw [ENNReal.tsum_eq_zero]
  intro v
  rw [if_neg]
  intro heq
  have hvnot : ¬v.1.val < t.val := by
    intro hv
    have hval : v.1.val = voter.val := by omega
    exact v.2 (Fin.ext hval)
  have htop : topChoice ((TwoCandidate.chainProfile n t).delete voter) v = false := by
    change topChoice (TwoCandidate.chainProfile n t) v.1 = false
    rw [topChoice_chainProfile]
    simp [hvnot]
  rw [htop] at heq
  simp at heq

theorem realMass_deletionOutcome_oneThreshold_true
    (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
    Lottery.realMass
      (deletionOutcome (TwoCandidate.chainProfile n (oneThreshold n (by omega)))
        (firstVoter n (by omega)) (by simpa using hn)) true = 0 := by
  letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
  exact realMass_deletionOutcome_chainProfile_true_eq_zero n
    (oneThreshold n (by omega)) (firstVoter n (by omega))
    (by simpa using hn) rfl rfl

/-- P087: the four point probabilities of Random Dictatorship before and
after deleting the unique voter whose top choice is `true`.  On `Bool`, these
probabilities are exactly the two lottery identities in the manuscript. -/
theorem oneThreshold_distribution_realMass
    (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
    let sigma := TwoCandidate.chainProfile n (oneThreshold n (by omega))
    let voter := firstVoter n (by omega)
    (Lottery.realMass (outcome sigma) false = ((n - 1 : ℕ) : ℝ) / n ∧
      Lottery.realMass (outcome sigma) true = 1 / (n : ℝ)) ∧
    (Lottery.realMass (deletionOutcome sigma voter (by simpa using hn)) false = 1 ∧
      Lottery.realMass (deletionOutcome sigma voter (by simpa using hn)) true = 0) := by
  letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
  let sigma := TwoCandidate.chainProfile n (oneThreshold n (by omega))
  let voter := firstVoter n (by omega)
  have horiginalTrue : Lottery.realMass (outcome sigma) true = 1 / (n : ℝ) := by
    simpa [sigma, oneThreshold] using
      (realMass_outcome_chainProfile_true n (oneThreshold n (by omega)))
  have hdeletedTrue :
      Lottery.realMass (deletionOutcome sigma voter (by simpa using hn)) true = 0 := by
    simpa [sigma, voter] using realMass_deletionOutcome_oneThreshold_true n hn
  have horiginalSum := Lottery.sum_realMass_eq_one (outcome sigma)
  have hdeletedSum :=
    Lottery.sum_realMass_eq_one (deletionOutcome sigma voter (by simpa using hn))
  rw [Fintype.sum_bool, horiginalTrue] at horiginalSum
  rw [Fintype.sum_bool, hdeletedTrue] at hdeletedSum
  have hnR : (0 : ℝ) < n := by positivity
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  refine ⟨⟨?_, horiginalTrue⟩, ⟨?_, hdeletedTrue⟩⟩
  · calc
      Lottery.realMass (outcome sigma) false = 1 - 1 / (n : ℝ) := by linarith
      _ = ((n : ℝ) - 1) / n := by field_simp
      _ = ((n - 1 : ℕ) : ℝ) / n := by rw [hcast]
  · linarith

theorem oneThreshold_optimalSocialCost
    (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
    optimalSocialCost
      (DeterministicSensitivity.splitMetric n (oneThreshold n (by omega))) =
        1 / (n : ℝ) := by
  letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
  rw [DeterministicSensitivity.split_optimalSocialCost n (by omega)]
  simp only [oneThreshold]
  have hnum : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n - 1 by omega)
  have hle : (1 : ℝ) / n ≤ ((n - 1 : ℕ) : ℝ) / n :=
    (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n)).2 hnum
  rw [min_eq_left (by simpa [one_div] using hle)]
  norm_num

theorem oneThreshold_deletionEMD
    (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
    Transport.candidateEMD
      (DeterministicSensitivity.splitMetric n (oneThreshold n (by omega)))
      (outcome (TwoCandidate.chainProfile n (oneThreshold n (by omega))))
      (deletionOutcome (TwoCandidate.chainProfile n (oneThreshold n (by omega)))
        (firstVoter n (by omega)) (by simpa using hn)) =
      1 / (n : ℝ) := by
  letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
  rw [DeterministicSensitivity.split_candidateEMD]
  rw [realMass_outcome_chainProfile_true n (oneThreshold n (by omega))]
  rw [realMass_deletionOutcome_oneThreshold_true n hn]
  simp [oneThreshold]

/-- The normalized movement under one deletion. -/
def normalizedDeletionDistance
    {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (d : ConsistentPseudoMetric sigma) (voter : V)
    (hV : 2 ≤ Fintype.card V) : ENNReal :=
  extendedRatio
    (Transport.candidateEMD d (outcome sigma) (deletionOutcome sigma voter hV))
    (optimalSocialCost d)

/-- Size-fixed average deletion sensitivity of Random Dictatorship. -/
def averageSensitivity (C : Type*) [Fintype C] [Nonempty C]
    (n : ℕ) (hn : 2 ≤ n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⨆ sigma : Profile (Fin n) C,
    ⨆ d : {d : ConsistentPseudoMetric sigma // 0 < optimalSocialCost d},
      extendedRatio
        ((∑ voter : Fin n,
          Transport.candidateEMD d.1 (outcome sigma)
            (deletionOutcome sigma voter (by simpa using hn))) / n)
        (optimalSocialCost d.1)

/-- Size-fixed worst-case deletion sensitivity on two candidates. -/
def worstCaseSensitivity (n : ℕ) (hn : 2 ≤ n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⨆ sigma : Profile (Fin n) Bool,
    ⨆ d : {d : ConsistentPseudoMetric sigma // 0 < optimalSocialCost d},
      ⨆ voter : Fin n,
        normalizedDeletionDistance sigma d.1 voter (by simpa using hn)

theorem averageSensitivity_le
    (C : Type*) [Fintype C] [Nonempty C] (n : ℕ) (hn : 2 ≤ n) :
    averageSensitivity C n hn ≤ ENNReal.ofReal (4 / (n : ℝ)) := by
  letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
  unfold averageSensitivity
  refine iSup_le fun sigma ↦ ?_
  refine iSup_le fun d ↦ ?_
  obtain ⟨o, ho⟩ := exists_optimalCandidate d.1
  rw [extendedRatio_of_pos_denominator d.2]
  apply ENNReal.ofReal_mono
  apply (div_le_iff₀ d.2).2
  simpa using
    average_deletion_unnormalized_le d.1 o ho (by simpa using hn)

theorem worstCaseSensitivity_lower
    (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ worstCaseSensitivity n hn := by
  let voter := firstVoter n (by omega)
  let threshold := oneThreshold n (by omega)
  letI : Nonempty (Fin n) := ⟨voter⟩
  let sigma := TwoCandidate.chainProfile n threshold
  let d := DeterministicSensitivity.splitMetric n threshold
  have hopt : optimalSocialCost d = 1 / (n : ℝ) := by
    exact oneThreshold_optimalSocialCost n hn
  have hoptpos : 0 < optimalSocialCost d := by rw [hopt]; positivity
  have hemd :
      Transport.candidateEMD d (outcome sigma)
        (deletionOutcome sigma voter (by simpa using hn)) = 1 / (n : ℝ) := by
    exact oneThreshold_deletionEMD n hn
  have hnorm :
      normalizedDeletionDistance sigma d voter (by simpa using hn) = 1 := by
    unfold normalizedDeletionDistance
    rw [hemd, hopt]
    unfold extendedRatio
    have hpos : 0 < (1 / (n : ℝ)) := by positivity
    exact ENNReal.div_self (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))
      ENNReal.ofReal_ne_top
  unfold worstCaseSensitivity
  refine hnorm.ge.trans ?_
  exact le_iSup_of_le sigma
    (le_iSup_of_le (⟨d, hoptpos⟩ : {d : ConsistentPseudoMetric sigma //
      0 < optimalSocialCost d}) (le_iSup (fun v ↦
        normalizedDeletionDistance sigma d v (by simpa using hn)) voter))

/-- The four size-fixed conclusions of `prop:rd`. -/
theorem guarantees
    (C : Type*) [Fintype C] [Nonempty C] (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
    ruleDistortion
        (fun sigma : Profile (Fin n) C ↦ outcome sigma) ≤
      ENNReal.ofReal (3 - 2 / (n : ℝ)) ∧
    averageSensitivity C n hn ≤ ENNReal.ofReal (4 / (n : ℝ)) ∧
    1 ≤ worstCaseSensitivity n hn ∧
    ApproxDifferentiallyPrivate
      (fun sigma : Profile (Fin n) C ↦ outcome sigma) 0 (1 / (n : ℝ)) := by
  letI : Nonempty (Fin n) := ⟨firstVoter n (by omega)⟩
  refine ⟨?_, averageSensitivity_le C n hn, worstCaseSensitivity_lower n hn, ?_⟩
  · simpa using (ruleDistortion_le (V := Fin n) (C := C))
  · simpa using (approximateDifferentialPrivacy (V := Fin n) (C := C))


end

end MetricVoting.RandomDictatorship


