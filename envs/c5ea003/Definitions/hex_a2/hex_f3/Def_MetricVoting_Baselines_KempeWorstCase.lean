-- Prove2me | Definitions.hex_a2.hex_f3.Def_MetricVoting_Baselines_KempeWorstCase
-- name    : MetricVoting_Baselines_KempeWorstCase
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:21:08.822546+00:00
-- url     : https://prove2.me/theorems/a2f3d10b-4328-58a4-85e4-f238fd37a403
-- title:
--   Three-candidate worst-case witness for Kempe's rule
-- statement:
--   Candidates `a` and `c` are co-located, while `b` is at distance one.  One
--   voter is co-located with `b`; all other voters are co-located with `a`.

import Definitions.hex_f7.hex_d5.Def_MetricVoting_Baselines_KempeDisplayClaims

/-!
# Three-candidate worst-case witness for Kempe's rule

Candidates `a` and `c` are co-located, while `b` is at distance one.  One
voter is co-located with `b`; all other voters are co-located with `a`.
-/

set_option autoImplicit false

namespace MetricVoting.Kempe

open scoped BigOperators ENNReal Classical NNReal

noncomputable section

universe v

/-- A concrete three-candidate type. -/
abbrev ThreeCandidate := Option Bool

def candidateA : ThreeCandidate := none
def candidateB : ThreeCandidate := some true
def candidateC : ThreeCandidate := some false

def standardThreeCode : ThreeCandidate → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem standardThreeCode_injective : Function.Injective standardThreeCode := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [standardThreeCode] at *

@[reducible]
def standardThreeOrder : LinearOrder ThreeCandidate :=
  LinearOrder.lift' standardThreeCode standardThreeCode_injective

def reverseThreeCode : ThreeCandidate → ℕ
  | none => 2
  | some false => 1
  | some true => 0

theorem reverseThreeCode_injective : Function.Injective reverseThreeCode := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [reverseThreeCode] at *

/-- Reverse of `standardThreeOrder`. -/
@[reducible]
def reverseThreeOrder : LinearOrder ThreeCandidate :=
  LinearOrder.lift' reverseThreeCode reverseThreeCode_injective

theorem topCandidate_standardThree :
    RandomDictatorship.topCandidate
      standardThreeOrder = candidateA := by
  rcases RandomDictatorship.topCandidate_eq_or_ranksAbove
    standardThreeOrder candidateA with h | h
  · exact h
  · change @LT.lt ThreeCandidate standardThreeOrder.toLT
      (RandomDictatorship.topCandidate standardThreeOrder) candidateA at h
    change standardThreeCode (RandomDictatorship.topCandidate standardThreeOrder) <
      standardThreeCode candidateA at h
    cases htop : RandomDictatorship.topCandidate standardThreeOrder <;>
      simp [standardThreeCode, candidateA, htop] at h

theorem topCandidate_reverseThree :
    RandomDictatorship.topCandidate reverseThreeOrder = candidateB := by
  rcases RandomDictatorship.topCandidate_eq_or_ranksAbove
    reverseThreeOrder candidateB with h | h
  · exact h
  · change @LT.lt ThreeCandidate reverseThreeOrder.toLT
      (RandomDictatorship.topCandidate reverseThreeOrder) candidateB at h
    change reverseThreeCode (RandomDictatorship.topCandidate reverseThreeOrder) <
      reverseThreeCode candidateB at h
    cases htop : RandomDictatorship.topCandidate reverseThreeOrder with
    | none => simp [reverseThreeCode, candidateB, htop] at h
    | some x =>
        cases x <;> simp [reverseThreeCode, candidateB, htop] at h

def distinguishedVoter (n : ℕ) (hn : 0 < n) : Fin n := ⟨0, hn⟩

@[reducible]
def witnessProfile (n : ℕ) (hn : 0 < n) : Profile (Fin n) ThreeCandidate :=
  fun voter ↦ if voter = distinguishedVoter n hn then reverseThreeOrder
    else standardThreeOrder

theorem topChoice_witnessProfile
    (n : ℕ) (hn : 0 < n) (voter : Fin n) :
    RandomDictatorship.topChoice (witnessProfile n hn) voter =
      if voter = distinguishedVoter n hn then candidateB else candidateA := by
  by_cases h : voter = distinguishedVoter n hn
  · simp [RandomDictatorship.topChoice, witnessProfile, h, topCandidate_reverseThree]
  · simp [RandomDictatorship.topChoice, witnessProfile, h, topCandidate_standardThree]

def witnessCoordinate (n : ℕ) (hn : 0 < n)
    (x : Fin n ⊕ ThreeCandidate) : ℝ :=
  match x with
  | Sum.inl voter => if voter = distinguishedVoter n hn then 1 else 0
  | Sum.inr c => if c = candidateB then 1 else 0

@[reducible]
def witnessPseudoMetricSpace (n : ℕ) (hn : 0 < n) :
    PseudoMetricSpace (Fin n ⊕ ThreeCandidate) :=
  PseudoMetricSpace.induced (witnessCoordinate n hn) inferInstance

theorem witness_consistent (n : ℕ) (hn : 0 < n) :
    PseudoMetricConsistent (witnessProfile n hn)
      (witnessPseudoMetricSpace n hn) := by
  intro voter x y hxy
  change dist (witnessCoordinate n hn (Sum.inl voter))
      (witnessCoordinate n hn (Sum.inr x)) ≤
    dist (witnessCoordinate n hn (Sum.inl voter))
      (witnessCoordinate n hn (Sum.inr y))
  by_cases hv : voter = distinguishedVoter n hn
  · change @LT.lt ThreeCandidate (witnessProfile n hn voter).toLT x y at hxy
    rw [witnessProfile, if_pos hv] at hxy
    change reverseThreeCode x < reverseThreeCode y at hxy
    fin_cases x <;> fin_cases y <;>
      simp [reverseThreeCode, witnessCoordinate,
        candidateA, candidateB, candidateC, hv] at hxy ⊢
  · change @LT.lt ThreeCandidate (witnessProfile n hn voter).toLT x y at hxy
    rw [witnessProfile, if_neg hv] at hxy
    change standardThreeCode x < standardThreeCode y at hxy
    fin_cases x <;> fin_cases y <;>
      simp [standardThreeCode, witnessCoordinate,
        candidateA, candidateB, candidateC, hv] at hxy ⊢

def witnessMetric (n : ℕ) (hn : 0 < n) :
    ConsistentPseudoMetric (witnessProfile n hn) where
  space := witnessPseudoMetricSpace n hn
  consistent := witness_consistent n hn

theorem sum_eq_distinguished_nat (n : ℕ) (hn : 0 < n) :
    ∑ voter : Fin n,
      (if voter = distinguishedVoter n hn then 1 else 0) = 1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun voter : Fin n ↦ if voter = distinguishedVoter n hn then 1 else 0)
    (distinguishedVoter n hn)]
  simp

theorem sum_ne_distinguished_nat (n : ℕ) (hn : 0 < n) :
    ∑ voter : Fin n,
      (if voter = distinguishedVoter n hn then 0 else 1) = n - 1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun voter : Fin n ↦ if voter = distinguishedVoter n hn then 0 else 1)
    (distinguishedVoter n hn)]
  simp only [if_pos, zero_add]
  have hsum :
      (∑ voter : {voter : Fin n // voter ≠ distinguishedVoter n hn},
        if voter.1 = distinguishedVoter n hn then 0 else 1) =
      ∑ _voter : {voter : Fin n // voter ≠ distinguishedVoter n hn}, 1 := by
    apply Finset.sum_congr rfl
    intro voter _
    simp [voter.2]
  rw [hsum]
  simp [card_subtype_ne]

theorem topCount_witness_candidateB (n : ℕ) (hn : 0 < n) :
    topCount (witnessProfile n hn) candidateB = 1 := by
  classical
  unfold topCount
  simp_rw [topChoice_witnessProfile]
  have hba : candidateB ≠ candidateA := by simp [candidateA, candidateB]
  convert sum_eq_distinguished_nat n hn using 1
  apply Finset.sum_congr rfl
  intro voter _
  by_cases hv : voter = distinguishedVoter n hn <;> simp [hv, hba, Ne.symm hba]

theorem topCount_witness_candidateA (n : ℕ) (hn : 0 < n) :
    topCount (witnessProfile n hn) candidateA = n - 1 := by
  classical
  unfold topCount
  simp_rw [topChoice_witnessProfile]
  have hab : candidateB ≠ candidateA := by simp [candidateA, candidateB]
  convert sum_ne_distinguished_nat n hn using 1
  apply Finset.sum_congr rfl
  intro voter _
  by_cases hv : voter = distinguishedVoter n hn <;> simp [hv, hab]

theorem topCount_witness_candidateC (n : ℕ) (hn : 0 < n) :
    topCount (witnessProfile n hn) candidateC = 0 := by
  classical
  unfold topCount
  simp_rw [topChoice_witnessProfile]
  apply Finset.sum_eq_zero
  intro voter _
  by_cases hv : voter = distinguishedVoter n hn <;>
    simp [hv, candidateA, candidateB, candidateC]

theorem squareTotal_witness (n : ℕ) (hn : 0 < n) :
    squareTotal (witnessProfile n hn) = (n - 1) ^ 2 + 1 := by
  unfold squareTotal
  rw [show (Finset.univ : Finset ThreeCandidate) =
      {candidateA, candidateB, candidateC} by
    ext c
    fin_cases c <;> simp [candidateA, candidateB, candidateC]]
  change topCount (witnessProfile n hn) candidateA ^ 2 +
      (topCount (witnessProfile n hn) candidateB ^ 2 +
        topCount (witnessProfile n hn) candidateC ^ 2) = (n - 1) ^ 2 + 1
  rw [topCount_witness_candidateA, topCount_witness_candidateB,
    topCount_witness_candidateC]
  norm_num

@[simp]
theorem witness_candidateDistance_B_A (n : ℕ) (hn : 0 < n) :
    (witnessMetric n hn).candidateDistance candidateB candidateA = 1 := by
  change dist (witnessCoordinate n hn (Sum.inr candidateB))
    (witnessCoordinate n hn (Sum.inr candidateA)) = 1
  change dist (1 : ℝ) (if candidateA = candidateB then 1 else 0) = 1
  rw [if_neg (by simp [candidateA, candidateB])]
  norm_num

@[simp]
theorem witness_candidateDistance_B_B (n : ℕ) (hn : 0 < n) :
    (witnessMetric n hn).candidateDistance candidateB candidateB = 0 := by
  exact (witnessMetric n hn).candidateDistance_self candidateB

@[simp]
theorem witness_candidateDistance_B_C (n : ℕ) (hn : 0 < n) :
    (witnessMetric n hn).candidateDistance candidateB candidateC = 1 := by
  change dist (witnessCoordinate n hn (Sum.inr candidateB))
    (witnessCoordinate n hn (Sum.inr candidateC)) = 1
  norm_num [witnessCoordinate, candidateB, candidateC]

theorem witness_voterDistance_A (n : ℕ) (hn : 0 < n) (voter : Fin n) :
    (witnessMetric n hn).voterCandidateDistance voter candidateA =
      if voter = distinguishedVoter n hn then 1 else 0 := by
  change dist (witnessCoordinate n hn (Sum.inl voter))
    (witnessCoordinate n hn (Sum.inr candidateA)) = _
  by_cases hv : voter = distinguishedVoter n hn <;>
    simp [witnessCoordinate, candidateA, candidateB, hv]

theorem witness_voterDistance_B (n : ℕ) (hn : 0 < n) (voter : Fin n) :
    (witnessMetric n hn).voterCandidateDistance voter candidateB =
      if voter = distinguishedVoter n hn then 0 else 1 := by
  change dist (witnessCoordinate n hn (Sum.inl voter))
    (witnessCoordinate n hn (Sum.inr candidateB)) = _
  by_cases hv : voter = distinguishedVoter n hn <;>
    simp [witnessCoordinate, candidateB, hv]

theorem witness_voterDistance_C (n : ℕ) (hn : 0 < n) (voter : Fin n) :
    (witnessMetric n hn).voterCandidateDistance voter candidateC =
      if voter = distinguishedVoter n hn then 1 else 0 := by
  change dist (witnessCoordinate n hn (Sum.inl voter))
    (witnessCoordinate n hn (Sum.inr candidateC)) = _
  by_cases hv : voter = distinguishedVoter n hn <;>
    simp [witnessCoordinate, candidateB, candidateC, hv]

theorem witness_candidateSocialCost_A (n : ℕ) (hn : 0 < n) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
    candidateSocialCost (witnessMetric n hn) candidateA = 1 / (n : ℝ) := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
  unfold candidateSocialCost
  simp_rw [witness_voterDistance_A]
  rw [show Fintype.card (Fin n) = n by simp]
  exact congrArg (fun x : ℝ ↦ x / n) (by
    exact_mod_cast sum_eq_distinguished_nat n hn)

theorem witness_candidateSocialCost_B (n : ℕ) (hn : 0 < n) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
    candidateSocialCost (witnessMetric n hn) candidateB =
      ((n - 1 : ℕ) : ℝ) / n := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
  unfold candidateSocialCost
  simp_rw [witness_voterDistance_B]
  rw [show Fintype.card (Fin n) = n by simp]
  exact congrArg (fun x : ℝ ↦ x / n) (by
    exact_mod_cast sum_ne_distinguished_nat n hn)

theorem witness_candidateSocialCost_C (n : ℕ) (hn : 0 < n) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
    candidateSocialCost (witnessMetric n hn) candidateC = 1 / (n : ℝ) := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
  unfold candidateSocialCost
  simp_rw [witness_voterDistance_C]
  rw [show Fintype.card (Fin n) = n by simp]
  exact congrArg (fun x : ℝ ↦ x / n) (by
    exact_mod_cast sum_eq_distinguished_nat n hn)

theorem witness_optimalSocialCost (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n (by omega)⟩
    optimalSocialCost (witnessMetric n (by omega)) = 1 / (n : ℝ) := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n (by omega)⟩
  apply le_antisymm
  · rw [← witness_candidateSocialCost_A n (by omega)]
    exact optimalSocialCost_le _ _
  · obtain ⟨c, hc⟩ := exists_optimalCandidate (witnessMetric n (by omega))
    rw [← hc]
    cases c with
    | none =>
        simpa [candidateA] using
          (witness_candidateSocialCost_A n (by omega)).ge
    | some b =>
        cases b with
        | false =>
            simpa [candidateC] using
              (witness_candidateSocialCost_C n (by omega)).ge
        | true =>
            have hcost := witness_candidateSocialCost_B n (by omega)
            have hone : (1 : ℝ) ≤ (n - 1 : ℕ) := by
              exact_mod_cast (show 1 ≤ n - 1 by omega)
            have hdiv :=
              (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < n)).2 hone
            rw [show candidateSocialCost (witnessMetric n (by omega)) (some true) =
                ((n - 1 : ℕ) : ℝ) / n by
              simpa [candidateB] using hcost]
            simpa [one_div] using hdiv

theorem threeCandidate_card : Fintype.card ThreeCandidate = 3 := by
  decide

def threeCandidateCardHyp : 2 ≤ Fintype.card ThreeCandidate := by
  norm_num [threeCandidate_card]

theorem finCardAtLeastTwo (n : ℕ) (hn : 2 ≤ n) :
    2 ≤ Fintype.card (Fin n) := by
  simpa using hn

theorem realMass_squaredPlurality_witness_B (n : ℕ) (hn : 0 < n) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
    Lottery.realMass (squaredPlurality (witnessProfile n hn)) candidateB =
      1 / (((n - 1 : ℕ) : ℝ) ^ 2 + 1) := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
  rw [realMass_squaredPlurality, topCount_witness_candidateB,
    squareTotal_witness]
  norm_num

theorem realMass_randomDictatorship_witness_B (n : ℕ) (hn : 0 < n) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
    Lottery.realMass (RandomDictatorship.outcome (witnessProfile n hn)) candidateB =
      1 / (n : ℝ) := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
  change Lottery.realMass
    (PMF.map (RandomDictatorship.topChoice (witnessProfile n hn))
      (PMF.uniformOfFintype (Fin n))) candidateB = 1 / (n : ℝ)
  rw [RandomDictatorship.realMass_map_uniform]
  rw [show Fintype.card (Fin n) = n by simp]
  simp [topChoice_witnessProfile, candidateA, candidateB]

theorem realMass_outcome_witness_B (n : ℕ) (hn : 0 < n) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
    Lottery.realMass
        (outcome threeCandidateCardHyp (witnessProfile n hn)) candidateB =
      1 / (2 * (n : ℝ)) +
        1 / (2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1)) := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
  change Transport.probabilityMass
      (outcome threeCandidateCardHyp (witnessProfile n hn)) candidateB = _
  rw [probabilityMass_outcome]
  change (componentWeight ThreeCandidate : ℝ) *
      Lottery.realMass (squaredPlurality (witnessProfile n hn)) candidateB +
    ((1 - componentWeight ThreeCandidate : ℝ≥0) : ℝ) *
      Lottery.realMass (RandomDictatorship.outcome (witnessProfile n hn)) candidateB = _
  rw [realMass_squaredPlurality_witness_B,
    realMass_randomDictatorship_witness_B]
  have hweight : (componentWeight ThreeCandidate : ℝ) = 1 / 2 := by
    rw [componentWeight_real ThreeCandidate threeCandidateCardHyp,
      threeCandidate_card]
    norm_num
  rw [NNReal.coe_sub (componentWeight_le_one ThreeCandidate threeCandidateCardHyp)]
  rw [hweight]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hS0 : (((n - 1 : ℕ) : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  field_simp [hn0, hS0]
  <;> norm_num
  <;> ring

theorem topCount_deleted_witness_B (n : ℕ) (hn : 2 ≤ n) :
    let voter := distinguishedVoter n (by omega)
    topCount ((witnessProfile n (by omega)).delete voter) candidateB = 0 := by
  dsimp only
  unfold topCount
  apply Finset.sum_eq_zero
  intro u _
  have htop : RandomDictatorship.topChoice
      ((witnessProfile n (by omega)).delete (distinguishedVoter n (by omega))) u =
        candidateA := by
    change RandomDictatorship.topChoice (witnessProfile n (by omega)) u.1 = candidateA
    rw [topChoice_witnessProfile]
    simp [u.2]
  rw [htop]
  simp [candidateA, candidateB]

theorem topChoice_deleted_witness_A (n : ℕ) (hn : 2 ≤ n)
    (u : {u : Fin n // u ≠ distinguishedVoter n (by omega)}) :
    RandomDictatorship.topChoice
      ((witnessProfile n (by omega)).delete (distinguishedVoter n (by omega))) u =
        candidateA := by
  change RandomDictatorship.topChoice (witnessProfile n (by omega)) u.1 = candidateA
  rw [topChoice_witnessProfile]
  simp [u.2]

theorem realMass_squaredDeletion_witness_B (n : ℕ) (hn : 2 ≤ n) :
    let voter := distinguishedVoter n (by omega)
    letI : Nonempty (Fin n) := ⟨voter⟩
    Lottery.realMass
      (squaredDeletionOutcome (witnessProfile n (by omega)) voter
        (by simpa only [Fintype.card_fin] using hn))
      candidateB = 0 := by
  dsimp only
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n (by omega)⟩
  letI : Nonempty {u : Fin n // u ≠ distinguishedVoter n (by omega)} :=
    SensitivityBoundary.remainingVotersNonempty (distinguishedVoter n (by omega))
      (by simpa only [Fintype.card_fin] using hn)
  rw [squaredDeletionOutcome_eq]
  unfold Lottery.realMass squaredPlurality squaredWeight
  rw [PMF.ofFintype_apply]
  simp only [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_natCast]
  unfold topCount
  simp_rw [topChoice_deleted_witness_A n hn]
  simp [candidateA, candidateB]

theorem realMass_rdDeletion_witness_B (n : ℕ) (hn : 2 ≤ n) :
    let voter := distinguishedVoter n (by omega)
    letI : Nonempty (Fin n) := ⟨voter⟩
    Lottery.realMass
      (RandomDictatorship.deletionOutcome (witnessProfile n (by omega)) voter
        (by simpa only [Fintype.card_fin] using hn)) candidateB = 0 := by
  dsimp only
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n (by omega)⟩
  letI : Nonempty {u : Fin n // u ≠ distinguishedVoter n (by omega)} :=
    SensitivityBoundary.remainingVotersNonempty (distinguishedVoter n (by omega))
      (by simpa only [Fintype.card_fin] using hn)
  rw [RandomDictatorship.deletionOutcome_eq]
  unfold RandomDictatorship.outcome
  unfold Lottery.realMass
  rw [PMF.map_apply]
  rw [ENNReal.toReal_eq_zero_iff]
  left
  rw [ENNReal.tsum_eq_zero]
  intro u
  rw [if_neg]
  intro heq
  have htop := topChoice_deleted_witness_A n hn u
  rw [htop] at heq
  exact (by simpa [candidateA, candidateB] using heq)

theorem realMass_deletionOutcome_witness_B
    (n : ℕ) (hn : 2 ≤ n) (hpos : 0 < n)
    (hV : 2 ≤ Fintype.card (Fin n)) :
    let voter := distinguishedVoter n hpos
    letI : Nonempty (Fin n) := ⟨voter⟩
    Lottery.realMass
      (deletionOutcome threeCandidateCardHyp (witnessProfile n hpos) voter hV)
        candidateB = 0 := by
  dsimp only
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hpos⟩
  change Transport.probabilityMass
    (deletionOutcome threeCandidateCardHyp (witnessProfile n hpos)
      (distinguishedVoter n hpos) hV) candidateB = 0
  change Transport.probabilityMass
    (Transport.mixPMF (componentWeight ThreeCandidate)
      (componentWeight_le_one ThreeCandidate threeCandidateCardHyp)
      (squaredDeletionOutcome (witnessProfile n hpos)
        (distinguishedVoter n hpos) hV)
      (RandomDictatorship.deletionOutcome (witnessProfile n hpos)
        (distinguishedVoter n hpos) hV)) candidateB = 0
  rw [Transport.probabilityMass_mixPMF]
  change (componentWeight ThreeCandidate : ℝ) *
      Lottery.realMass
        (squaredDeletionOutcome (witnessProfile n hpos)
          (distinguishedVoter n hpos) hV)
          candidateB +
    ((1 - componentWeight ThreeCandidate : ℝ≥0) : ℝ) *
      Lottery.realMass
        (RandomDictatorship.deletionOutcome (witnessProfile n hpos)
          (distinguishedVoter n hpos) hV) candidateB = 0
  rw [realMass_squaredDeletion_witness_B n hn,
    realMass_rdDeletion_witness_B n hn]
  ring

/-- If the target lottery has no mass at the isolated candidate `b`, every
unit of source mass at `b` must move distance one. -/
theorem witness_candidateEMD_ge_mass_B
    (n : ℕ) (hn : 0 < n) (p q : Lottery ThreeCandidate)
    (hq : Lottery.realMass q candidateB = 0) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
    Lottery.realMass p candidateB ≤
      Transport.candidateEMD (witnessMetric n hn) p q := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hn⟩
  letI : PseudoMetricSpace ThreeCandidate :=
    Transport.candidatePseudoMetric (witnessMetric n hn)
  change Lottery.realMass p candidateB ≤ Transport.emd p q
  apply le_csInf (Transport.feasibleCosts_nonempty p q)
  rintro _ ⟨coupling, rfl⟩
  have hqENN : q candidateB = 0 := by
    unfold Lottery.realMass at hq
    rcases (ENNReal.toReal_eq_zero_iff _).mp hq with h | h
    · exact h
    · exact (q.apply_ne_top candidateB h).elim
  have hjoint : coupling.joint (candidateB, candidateB) = 0 :=
    Transport.Coupling.joint_eq_zero_of_snd_eq_zero coupling
      candidateB candidateB hqENN
  have hfst :
      ∑ y : ThreeCandidate,
          Transport.probabilityMass coupling.joint (candidateB, y) =
        Lottery.realMass p candidateB := by
    have h := congrArg ENNReal.toReal (coupling.fst_marginal candidateB)
    rw [ENNReal.toReal_sum (fun y _ ↦ coupling.joint_apply_ne_top (candidateB, y))] at h
    exact h
  have hrow :
      ∑ y : ThreeCandidate,
          Transport.probabilityMass coupling.joint (candidateB, y) *
            dist candidateB y =
        ∑ y : ThreeCandidate,
          Transport.probabilityMass coupling.joint (candidateB, y) := by
    apply Finset.sum_congr rfl
    intro y _
    cases y with
    | none =>
        change Transport.probabilityMass coupling.joint (candidateB, candidateA) *
            (witnessMetric n hn).candidateDistance candidateB candidateA = _
        rw [witness_candidateDistance_B_A]
        simp only [mul_one, candidateA]
    | some b =>
        cases b with
        | false =>
            change Transport.probabilityMass coupling.joint (candidateB, candidateC) *
                (witnessMetric n hn).candidateDistance candidateB candidateC = _
            rw [witness_candidateDistance_B_C]
            simp only [mul_one, candidateC]
        | true =>
            have hmass :
                Transport.probabilityMass coupling.joint (candidateB, candidateB) = 0 := by
              simp [Transport.probabilityMass, hjoint]
            change Transport.probabilityMass coupling.joint (candidateB, candidateB) *
                (witnessMetric n hn).candidateDistance candidateB candidateB = _
            rw [hmass]
            simpa only [zero_mul, candidateB] using hmass.symm
  calc
    Lottery.realMass p candidateB =
        ∑ y : ThreeCandidate,
          Transport.probabilityMass coupling.joint (candidateB, y) := hfst.symm
    _ = ∑ y : ThreeCandidate,
          Transport.probabilityMass coupling.joint (candidateB, y) *
            dist candidateB y := hrow.symm
    _ ≤ ∑ x : ThreeCandidate, ∑ y : ThreeCandidate,
          Transport.probabilityMass coupling.joint (x, y) * dist x y := by
      have hnonneg (x : ThreeCandidate) :
          0 ≤ ∑ y : ThreeCandidate,
            Transport.probabilityMass coupling.joint (x, y) * dist x y :=
        Finset.sum_nonneg (fun y _ ↦
          mul_nonneg (Transport.probabilityMass_nonneg coupling.joint (x, y)) dist_nonneg)
      simpa using (Finset.single_le_sum
        (s := (Finset.univ : Finset ThreeCandidate))
        (fun x _ ↦ hnonneg x) (Finset.mem_univ candidateB))
    _ = Transport.transportCost dist coupling := rfl

/-- Normalized EMD caused by deleting one voter from Kempe's rule. -/
def normalizedDeletionDistance
    {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (sigma : Profile V C)
    (d : ConsistentPseudoMetric sigma) (voter : V)
    (hV : 2 ≤ Fintype.card V) : ENNReal :=
  extendedRatio
    (Transport.candidateEMD d (outcome hC sigma)
      (deletionOutcome hC sigma voter hV))
    (optimalSocialCost d)

/-- Size-fixed worst-case deletion sensitivity of Kempe's rule on three
candidates. -/
def worstCaseSensitivity (n : ℕ) (hn : 2 ≤ n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⨆ sigma : Profile (Fin n) ThreeCandidate,
    ⨆ d : {d : ConsistentPseudoMetric sigma // 0 < optimalSocialCost d},
      ⨆ voter : Fin n,
        normalizedDeletionDistance threeCandidateCardHyp sigma d.1 voter
          (finCardAtLeastTwo n hn)

theorem witness_deletionEMD_lower
    (n : ℕ) (hn : 2 ≤ n) (hpos : 0 < n)
    (hV : 2 ≤ Fintype.card (Fin n)) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n hpos⟩
    1 / (2 * (n : ℝ)) +
        1 / (2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1)) ≤
      Transport.candidateEMD (witnessMetric n hpos)
        (outcome threeCandidateCardHyp (witnessProfile n hpos))
        (deletionOutcome threeCandidateCardHyp (witnessProfile n hpos)
          (distinguishedVoter n hpos) hV) := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hpos⟩
  have hzero := realMass_deletionOutcome_witness_B n hn hpos hV
  have hlower := witness_candidateEMD_ge_mass_B n hpos
    (outcome threeCandidateCardHyp (witnessProfile n hpos))
    (deletionOutcome threeCandidateCardHyp (witnessProfile n hpos)
      (distinguishedVoter n hpos) hV) hzero
  rw [realMass_outcome_witness_B n hpos] at hlower
  exact hlower

theorem witness_normalizedDeletionDistance_lower
    (n : ℕ) (hn : 2 ≤ n) (hpos : 0 < n)
    (hV : 2 ≤ Fintype.card (Fin n)) :
    letI : Nonempty (Fin n) := ⟨distinguishedVoter n hpos⟩
    ENNReal.ofReal
        (1 / 2 + (n : ℝ) /
          (2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1))) ≤
      normalizedDeletionDistance threeCandidateCardHyp
        (witnessProfile n hpos) (witnessMetric n hpos)
        (distinguishedVoter n hpos) hV := by
  letI : Nonempty (Fin n) := ⟨distinguishedVoter n hpos⟩
  unfold normalizedDeletionDistance
  have hopt : optimalSocialCost (witnessMetric n hpos) = 1 / (n : ℝ) := by
    simpa using witness_optimalSocialCost n hn
  have hoptpos : 0 < optimalSocialCost (witnessMetric n hpos) := by
    rw [hopt]
    positivity
  rw [extendedRatio_of_pos_denominator hoptpos, hopt]
  apply ENNReal.ofReal_mono
  have hemd := witness_deletionEMD_lower n hn hpos hV
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hpos
  have hS : (0 : ℝ) < (((n - 1 : ℕ) : ℝ) ^ 2 + 1) := by positivity
  calc
    1 / 2 + (n : ℝ) / (2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1)) =
        (1 / (2 * (n : ℝ)) +
          1 / (2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1))) /
            (1 / (n : ℝ)) := by
      field_simp [ne_of_gt hnreal, ne_of_gt hS]
    _ ≤ Transport.candidateEMD (witnessMetric n hpos)
          (outcome threeCandidateCardHyp (witnessProfile n hpos))
          (deletionOutcome threeCandidateCardHyp (witnessProfile n hpos)
            (distinguishedVoter n hpos) hV) / (1 / (n : ℝ)) :=
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 1 / (n : ℝ))).2 hemd

theorem worstCaseSensitivity_lower (n : ℕ) (hn : 2 ≤ n) :
    ENNReal.ofReal
        (1 / 2 + (n : ℝ) /
          (2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1))) ≤
      worstCaseSensitivity n hn := by
  let hpos : 0 < n := by omega
  let voter := distinguishedVoter n hpos
  letI : Nonempty (Fin n) := ⟨voter⟩
  let sigma := witnessProfile n hpos
  let d := witnessMetric n hpos
  let hV : 2 ≤ Fintype.card (Fin n) := finCardAtLeastTwo n hn
  have hopt : optimalSocialCost d = 1 / (n : ℝ) := by
    simpa [d] using witness_optimalSocialCost n hn
  have hoptpos : 0 < optimalSocialCost d := by
    rw [hopt]
    positivity
  have hnorm := witness_normalizedDeletionDistance_lower n hn hpos hV
  unfold worstCaseSensitivity
  refine hnorm.trans ?_
  exact le_iSup_of_le sigma
    (le_iSup_of_le (⟨d, hoptpos⟩ :
      {d : ConsistentPseudoMetric sigma // 0 < optimalSocialCost d})
      (le_iSup (fun v ↦
        normalizedDeletionDistance threeCandidateCardHyp sigma d v
          (finCardAtLeastTwo n hn)) voter))

/-- The four conclusions of the manuscript's Kempe-rule proposition. -/
theorem guarantees
    (C : Type v) [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ruleDistortion
        (fun sigma : Profile (Fin n) C ↦ outcome hC sigma) ≤
      ENNReal.ofReal (3 - 2 / (Fintype.card C : ℝ)) ∧
    averageSensitivity C hC n hn ≤ ENNReal.ofReal (28 / (n : ℝ)) ∧
    ENNReal.ofReal
        (1 / 2 + (n : ℝ) /
          (2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1))) ≤
      worstCaseSensitivity n hn ∧
    ApproxDifferentiallyPrivate
      (fun sigma : Profile (Fin n) C ↦ outcome hC sigma) 0
        (min 1 (9 / (n : ℝ))) := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨ruleDistortion_le C hC,
    averageSensitivity_le C hC n hn, worstCaseSensitivity_lower n hn, ?_⟩
  simpa using (approximateDifferentialPrivacy (V := Fin n) hC)

end

end MetricVoting.Kempe


