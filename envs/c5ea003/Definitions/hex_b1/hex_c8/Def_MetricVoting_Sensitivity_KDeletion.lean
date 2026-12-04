-- Prove2me | Definitions.hex_b1.hex_c8.Def_MetricVoting_Sensitivity_KDeletion
-- name    : MetricVoting_Sensitivity_KDeletion
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:30:36.361602+00:00
-- url     : https://prove2.me/theorems/b1c8d597-d2f6-5742-81b7-09b73e7622f7
-- title:
--   Sensitivity under several voter deletions
-- statement:
--   Deleted voters are represented by an explicit finite subset `S` of the
--   original voter type.  The remaining type is literally `{v : V // v ∉ S}`;
--   there is no hidden identification with `Fin (n - |S|)`.

import Definitions.hex_cb.hex_7b.Def_MetricVoting_Sensitivity_Definitions
import Definitions.hex_c1.hex_3a.Def_MetricVoting_Transport_Triangle

/-!
# Sensitivity under several voter deletions

Deleted voters are represented by an explicit finite subset `S` of the
original voter type.  The remaining type is literally `{v : V // v ∉ S}`;
there is no hidden identification with `Fin (n - |S|)`.
-/

set_option autoImplicit false

namespace MetricVoting.Sensitivity

open scoped BigOperators ENNReal Classical

noncomputable section

universe u v

/-- The voters left after deleting the explicit finite set `S`. -/
abbrev RemainingVoters {V : Type u} (S : Finset V) := {v : V // v ∉ S}

/-- A fixed finite structure on an explicit remaining-voter subtype. -/
@[reducible] noncomputable def remainingFintype {V : Type u} [Fintype V]
    (S : Finset V) : Fintype (RemainingVoters S) :=
  Fintype.ofFinite (RemainingVoters S)

/-- Deleting `S` removes exactly `|S|` voters. -/
theorem card_remainingVoters {V : Type u} [Fintype V] (S : Finset V) :
    letI : Fintype (RemainingVoters S) := remainingFintype S
    Fintype.card (RemainingVoters S) = Fintype.card V - S.card := by
  classical
  have hinst : remainingFintype S =
      Subtype.fintype (fun v : V ↦ v ∉ S) := Subsingleton.elim _ _
  calc
    @Fintype.card (RemainingVoters S) (remainingFintype S) =
        @Fintype.card {v : V // v ∉ S}
          (Subtype.fintype (fun v : V ↦ v ∉ S)) :=
      congrArg (fun inst : Fintype {v : V // v ∉ S} ↦
        @Fintype.card {v : V // v ∉ S} inst) hinst
    _ = Fintype.card V - S.card := by
      rw [Fintype.card_subtype_compl (fun v : V ↦ v ∈ S)]
      simp

/-- A proper deletion set leaves a nonempty voter subtype. -/
theorem remainingVotersNonempty {V : Type u} [Fintype V] (S : Finset V)
    (hS : S.card < Fintype.card V) : Nonempty (RemainingVoters S) := by
  letI : Fintype (RemainingVoters S) := remainingFintype S
  apply Fintype.card_pos_iff.mp
  rw [card_remainingVoters]
  omega

/-- Restrict a profile to voters outside an explicit finite set. -/
@[reducible]
def deleteSetProfile {V : Type u} {C : Type v} (sigma : Profile V C)
    (S : Finset V) : Profile (RemainingVoters S) C :=
  fun voter ↦ sigma voter.1

@[simp]
theorem deleteSet_apply {V : Type u} {C : Type v}
    (sigma : Profile V C) (S : Finset V) (voter : RemainingVoters S) :
    deleteSetProfile sigma S voter = sigma voter.1 := rfl

/-- Inclusion of the explicit complement subtype into the original election. -/
def deletionSetEmbedding {V : Type u} {C : Type v} (S : Finset V) :
    (RemainingVoters S ⊕ C) → (V ⊕ C)
  | Sum.inl voter => Sum.inl voter.1
  | Sum.inr candidate => Sum.inr candidate

/-- Restrict an election pseudometric after deleting an explicit voter set. -/
def deleteSetMetric {V : Type u} {C : Type v} {sigma : Profile V C}
    (d : ConsistentPseudoMetric sigma) (S : Finset V) :
    ConsistentPseudoMetric (deleteSetProfile sigma S) where
  space := PseudoMetricSpace.induced (deletionSetEmbedding (C := C) S) d.space
  consistent := by
    intro voter a b hab
    exact d.ordinal_consistency hab

@[simp]
theorem deleteSet_voterCandidateDistance
    {V : Type u} {C : Type v} {sigma : Profile V C}
    (d : ConsistentPseudoMetric sigma) (S : Finset V)
    (voter : RemainingVoters S) (c : C) :
    (deleteSetMetric d S).voterCandidateDistance voter c =
      d.voterCandidateDistance voter.1 c := rfl

@[simp]
theorem deleteSet_candidateDistance
    {V : Type u} {C : Type v} {sigma : Profile V C}
    (d : ConsistentPseudoMetric sigma) (S : Finset V) (a b : C) :
    (deleteSetMetric d S).candidateDistance a b = d.candidateDistance a b := rfl

/-- Candidate EMD does not change when only the voter part of the metric is
restricted to an explicit complement subtype. -/
theorem candidateEMD_deleteSet {V : Type u} {C : Type v}
    {sigma : Profile V C} [Fintype C]
    (d : ConsistentPseudoMetric sigma) (S : Finset V)
    (p q : Lottery C) :
    Transport.candidateEMD (deleteSetMetric d S) p q =
      Transport.candidateEMD d p q := rfl

/-- Social cost of a candidate after deleting an explicit set, expanded as a
sum over the literal complement subtype. -/
theorem candidateSocialCost_deleteSet_eq
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric sigma)
    (S : Finset V) (c : C) (hS : S.card < Fintype.card V) :
    letI : Fintype (RemainingVoters S) := remainingFintype S
    letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS
    candidateSocialCost (deleteSetMetric d S) c =
      (∑ voter : RemainingVoters S,
        d.voterCandidateDistance voter.1 c) /
          (Fintype.card V - S.card : ℕ) := by
  letI : Fintype (RemainingVoters S) := remainingFintype S
  letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS
  unfold candidateSocialCost
  rw [card_remainingVoters]
  rfl

/-- Deleting `S` can increase the social cost of any fixed candidate by at
most the ratio of the original and remaining voter counts. -/
theorem candidateSocialCost_deleteSet_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric sigma) (S : Finset V) (c : C)
    (hS : S.card < Fintype.card V) :
    letI : Fintype (RemainingVoters S) := remainingFintype S
    letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS
    candidateSocialCost (deleteSetMetric d S) c ≤
      ((Fintype.card V : ℝ) / (Fintype.card V - S.card : ℕ)) *
        candidateSocialCost d c := by
  classical
  letI : Fintype (RemainingVoters S) := remainingFintype S
  letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS
  have hden : (0 : ℝ) < (Fintype.card V - S.card : ℕ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hS)
  have hsum :
      (∑ voter : RemainingVoters S,
          d.voterCandidateDistance voter.1 c) ≤
        ∑ voter : V, d.voterCandidateDistance voter c := by
    calc
      _ = ∑ voter ∈ (Finset.univ \ S),
          d.voterCandidateDistance voter c :=
        (Finset.sum_subtype (Finset.univ \ S) (by intro voter; simp)
          (fun voter : V ↦ d.voterCandidateDistance voter c)).symm
      _ ≤ ∑ voter ∈ (Finset.univ : Finset V),
          d.voterCandidateDistance voter c :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun voter _hmem _hnot ↦ d.distance_nonneg _ _)
      _ = _ := by simp
  rw [candidateSocialCost_deleteSet_eq d S c hS]
  unfold candidateSocialCost
  calc
    (∑ voter : RemainingVoters S,
        d.voterCandidateDistance voter.1 c) /
          (Fintype.card V - S.card : ℕ) ≤
      (∑ voter : V, d.voterCandidateDistance voter c) /
          (Fintype.card V - S.card : ℕ) :=
        (div_le_div_iff_of_pos_right hden).2 hsum
    _ = ((Fintype.card V : ℝ) /
          (Fintype.card V - S.card : ℕ)) *
        ((∑ voter : V, d.voterCandidateDistance voter c) /
          (Fintype.card V : ℝ)) := by
      have hn : (0 : ℝ) < Fintype.card V := by positivity
      field_simp

/-- The original optimal candidate gives the normalization comparison needed
by the multi-deletion proof. -/
theorem optimalSocialCost_deleteSet_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (S : Finset V)
    (hS : S.card < Fintype.card V) :
    letI : Fintype (RemainingVoters S) := remainingFintype S
    letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS
    optimalSocialCost (deleteSetMetric d S) ≤
      ((Fintype.card V : ℝ) / (Fintype.card V - S.card : ℕ)) *
        optimalSocialCost d := by
  letI : Fintype (RemainingVoters S) := remainingFintype S
  letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  calc
    optimalSocialCost (deleteSetMetric d S) ≤
        candidateSocialCost (deleteSetMetric d S) o :=
      optimalSocialCost_le (deleteSetMetric d S) o
    _ ≤ ((Fintype.card V : ℝ) /
          (Fintype.card V - S.card : ℕ)) * candidateSocialCost d o :=
      candidateSocialCost_deleteSet_le d S o hS
    _ = ((Fintype.card V : ℝ) /
          (Fintype.card V - S.card : ℕ)) * optimalSocialCost d := by rw [ho]

/-- Evaluate a rule on the profile obtained by deleting an explicit proper
subset of voters. -/
def outcomeDeleteSet {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) (sigma : Profile V C)
    (S : Finset V) (hS : S.card < Fintype.card V) : Lottery C :=
  letI : Fintype (RemainingVoters S) := remainingFintype S
  letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS
  F.outcome (deleteSetProfile sigma S)

/-- Endpoint EMD after deleting an explicit set, normalized by the optimum of
the original profile. -/
def normalizedKDeletionDistance {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) (sigma : Profile V C)
    (d : ConsistentPseudoMetric sigma) (S : Finset V)
    (hS : S.card < Fintype.card V) : ENNReal :=
  extendedRatio
    (Transport.candidateEMD d (F.outcome sigma)
      (outcomeDeleteSet F sigma S hS))
    (optimalSocialCost d)

/-- Voter labels do not affect a rule family's candidate lottery. -/
def VoterAnonymous {C : Type v} [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) : Prop :=
  ∀ {V W : Type u} [Fintype V] [Nonempty V]
      [Fintype W] [Nonempty W] (e : W ≃ V) (sigma : Profile V C),
    F.outcome (Profile.relabelVoters e sigma) = F.outcome sigma

/-- Uniform pointwise one-deletion rate, stated before taking any supremum. -/
def OneDeletionRateBound {C : Type v} [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) (A : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V]
      (sigma : Profile V C) (d : ConsistentPseudoMetric sigma)
      (voter : V) (hV : 2 ≤ Fintype.card V),
    letI : Fintype {w : V // w ≠ voter} := Fintype.ofFinite _
    letI : Nonempty {w : V // w ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    Transport.candidateEMD d (F.outcome sigma)
        (F.outcome (sigma.delete voter)) ≤
      (A / (Fintype.card V : ℝ)) * optimalSocialCost d

/-- The canonical equivalence between deleting `v` from an already restricted
profile and restricting directly to the complement of `insert v S`. -/
def insertRemainingEquivDelete {V : Type u} (S : Finset V) (v : V)
    (hv : v ∉ S) :
    RemainingVoters (insert v S) ≃
      {w : RemainingVoters S // w ≠ (⟨v, hv⟩ : RemainingVoters S)} where
  toFun w := by
    refine ⟨⟨w.1, ?_⟩, ?_⟩
    · intro hw
      exact w.2 (Finset.mem_insert_of_mem hw)
    · intro heq
      have hval : w.1 = v := congrArg Subtype.val heq
      exact w.2 (by simp [hval])
  invFun w := by
    refine ⟨w.1.1, ?_⟩
    simp only [Finset.mem_insert]
    rintro (heq | hmem)
    · apply w.2
      apply Subtype.ext
      exact heq
    · exact w.1.2 hmem
  left_inv w := by apply Subtype.ext; rfl
  right_inv w := by apply Subtype.ext; apply Subtype.ext; rfl

/-- The two ways of restricting the profile in
`insertRemainingEquivDelete` agree pointwise. -/
theorem deleteSetProfile_insert_eq_relabelVoters
    {V : Type u} {C : Type v} (sigma : Profile V C)
    (S : Finset V) (v : V) (hv : v ∉ S) :
    deleteSetProfile sigma (insert v S) =
      Profile.relabelVoters (insertRemainingEquivDelete S v hv)
        ((deleteSetProfile sigma S).delete
          (⟨v, hv⟩ : RemainingVoters S)) := by
  rfl

/-- An anonymous rule satisfying the ordinary one-deletion bound satisfies
the corresponding bound between consecutive explicit deletion subsets. -/
theorem explicitSubsetStep_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) (A : ℝ)
    (hanon : VoterAnonymous F) (hone : OneDeletionRateBound F A)
    (sigma : Profile V C) (d : ConsistentPseudoMetric sigma)
    (S : Finset V) (voter : V) (hvoter : voter ∉ S)
    (hS : S.card < Fintype.card V)
    (hinsert : (insert voter S).card < Fintype.card V) :
    letI : Fintype (RemainingVoters S) := remainingFintype S
    letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS
    Transport.candidateEMD d
        (outcomeDeleteSet F sigma S hS)
        (outcomeDeleteSet F sigma (insert voter S) hinsert) ≤
      (A / (Fintype.card V - S.card : ℕ)) *
        optimalSocialCost (deleteSetMetric d S) := by
  letI : Fintype (RemainingVoters S) := remainingFintype S
  letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS
  let currentVoter : RemainingVoters S := ⟨voter, hvoter⟩
  let Next := {w : RemainingVoters S // w ≠ currentVoter}
  letI : Fintype Next := Fintype.ofFinite Next
  have hnext : Nonempty (RemainingVoters (insert voter S)) :=
    remainingVotersNonempty (insert voter S) hinsert
  let equiv : RemainingVoters (insert voter S) ≃ Next :=
    insertRemainingEquivDelete S voter hvoter
  letI : Nonempty Next := Nonempty.map equiv hnext
  have hcard : Fintype.card (RemainingVoters S) =
      Fintype.card V - S.card := card_remainingVoters S
  have htwo : 2 ≤ Fintype.card (RemainingVoters S) := by
    rw [hcard]
    rw [Finset.card_insert_of_notMem hvoter] at hinsert
    omega
  have hstep := hone (deleteSetProfile sigma S) (deleteSetMetric d S)
    currentVoter htwo
  have hout :
      outcomeDeleteSet F sigma (insert voter S) hinsert =
        F.outcome ((deleteSetProfile sigma S).delete currentVoter) := by
    letI : Fintype (RemainingVoters (insert voter S)) :=
      remainingFintype (insert voter S)
    letI : Nonempty (RemainingVoters (insert voter S)) := hnext
    calc
      outcomeDeleteSet F sigma (insert voter S) hinsert =
          F.outcome (deleteSetProfile sigma (insert voter S)) := rfl
      _ = F.outcome (Profile.relabelVoters equiv
            ((deleteSetProfile sigma S).delete currentVoter)) := by
        rw [deleteSetProfile_insert_eq_relabelVoters]
      _ = F.outcome ((deleteSetProfile sigma S).delete currentVoter) :=
        hanon equiv ((deleteSetProfile sigma S).delete currentVoter)
  rw [outcomeDeleteSet, hout]
  rw [← candidateEMD_deleteSet d S]
  simpa [hcard] using hstep

/-- The complement of the empty deletion set is canonically equivalent to
the original voter type. -/
def emptyRemainingEquiv {V : Type u} : RemainingVoters (∅ : Finset V) ≃ V where
  toFun voter := voter.1
  invFun voter := ⟨voter, by simp⟩
  left_inv voter := by apply Subtype.ext; rfl
  right_inv _ := rfl

/-- Anonymity identifies the rule output on the explicit empty complement
with its output on the original profile. -/
theorem outcomeDeleteSet_empty
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) (hanon : VoterAnonymous F)
    (sigma : Profile V C) (h : (∅ : Finset V).card < Fintype.card V) :
    outcomeDeleteSet F sigma ∅ h = F.outcome sigma := by
  letI : Fintype (RemainingVoters (∅ : Finset V)) := remainingFintype ∅
  letI : Nonempty (RemainingVoters (∅ : Finset V)) :=
    remainingVotersNonempty ∅ h
  calc
    outcomeDeleteSet F sigma ∅ h =
        F.outcome (deleteSetProfile sigma ∅) := rfl
    _ = F.outcome (Profile.relabelVoters emptyRemainingEquiv sigma) := rfl
    _ = F.outcome sigma := hanon emptyRemainingEquiv sigma

/-- The exact normalization weight in the manuscript's `k`-deletion
corollary: `sum_{j<k} n / (n-j)^2`. -/
def deletionTelescopingWeight (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    (n : ℝ) / ((n - j : ℕ) : ℝ) ^ 2

@[simp]
theorem deletionTelescopingWeight_zero (n : ℕ) :
    deletionTelescopingWeight n 0 = 0 := by
  simp [deletionTelescopingWeight]

theorem deletionTelescopingWeight_succ (n k : ℕ) :
    deletionTelescopingWeight n (k + 1) =
      deletionTelescopingWeight n k +
        (n : ℝ) / ((n - k : ℕ) : ℝ) ^ 2 := by
  simp [deletionTelescopingWeight, Finset.sum_range_succ]

/-- P060: the endpoint movement after inserting one more deleted voter is
bounded by the preceding endpoint movement plus the new one-deletion step. -/
theorem candidateEMD_deleteSet_insert_triangle
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) (sigma : Profile V C)
    (d : ConsistentPseudoMetric sigma) (S : Finset V) (voter : V)
    (hS : S.card < Fintype.card V)
    (hinsert : (insert voter S).card < Fintype.card V) :
    Transport.candidateEMD d (F.outcome sigma)
        (outcomeDeleteSet F sigma (insert voter S) hinsert) ≤
      Transport.candidateEMD d (F.outcome sigma)
          (outcomeDeleteSet F sigma S hS) +
        Transport.candidateEMD d
          (outcomeDeleteSet F sigma S hS)
          (outcomeDeleteSet F sigma (insert voter S) hinsert) := by
  letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
  exact Transport.emd_triangle _ _ _

/-- Pointwise telescoping bound for deleting an arbitrary explicit voter
subset.  This is the core of `cor:k-deletion-average-sensitivity`: the
one-step `A/|V|` rate and anonymity are the only rule-specific assumptions. -/
theorem candidateEMD_deleteSet_le_telescopingWeight
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) (A : ℝ) (hA : 0 ≤ A)
    (hanon : VoterAnonymous F) (hone : OneDeletionRateBound F A)
    (sigma : Profile V C) (d : ConsistentPseudoMetric sigma)
    (S : Finset V) (hS : S.card < Fintype.card V) :
    Transport.candidateEMD d (F.outcome sigma)
        (outcomeDeleteSet F sigma S hS) ≤
      A * deletionTelescopingWeight (Fintype.card V) S.card *
        optimalSocialCost d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [outcomeDeleteSet_empty F hanon sigma hS]
      letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
      simp [Transport.candidateEMD]
  | @insert voter S hvoter ih =>
      have hS' : S.card < Fintype.card V := by
        rw [Finset.card_insert_of_notMem hvoter] at hS
        omega
      letI : Fintype (RemainingVoters S) := remainingFintype S
      letI : Nonempty (RemainingVoters S) := remainingVotersNonempty S hS'
      have hstep := explicitSubsetStep_le F A hanon hone sigma d S voter
        hvoter hS' hS
      have hprefix := ih hS'
      have hopt := optimalSocialCost_deleteSet_le d S hS'
      have hdenNat : 0 < Fintype.card V - S.card := Nat.sub_pos_of_lt hS'
      have hden : (0 : ℝ) < (Fintype.card V - S.card : ℕ) := by
        exact_mod_cast hdenNat
      have hcoeff : 0 ≤ A / (Fintype.card V - S.card : ℕ) := by positivity
      have hstep' :
          Transport.candidateEMD d
              (outcomeDeleteSet F sigma S hS')
              (outcomeDeleteSet F sigma (insert voter S) hS) ≤
            A * ((Fintype.card V : ℝ) /
                ((Fintype.card V - S.card : ℕ) : ℝ) ^ 2) *
              optimalSocialCost d := by
        calc
          Transport.candidateEMD d
              (outcomeDeleteSet F sigma S hS')
              (outcomeDeleteSet F sigma (insert voter S) hS) ≤
              (A / (Fintype.card V - S.card : ℕ)) *
                optimalSocialCost (deleteSetMetric d S) := hstep
          _ ≤ (A / (Fintype.card V - S.card : ℕ)) *
                (((Fintype.card V : ℝ) /
                  (Fintype.card V - S.card : ℕ)) *
                    optimalSocialCost d) :=
            mul_le_mul_of_nonneg_left hopt hcoeff
          _ = A * ((Fintype.card V : ℝ) /
                ((Fintype.card V - S.card : ℕ) : ℝ) ^ 2) *
              optimalSocialCost d := by
            field_simp
      letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
      calc
        Transport.candidateEMD d (F.outcome sigma)
            (outcomeDeleteSet F sigma (insert voter S) hS) ≤
            Transport.candidateEMD d (F.outcome sigma)
                (outcomeDeleteSet F sigma S hS') +
              Transport.candidateEMD d
                (outcomeDeleteSet F sigma S hS')
                (outcomeDeleteSet F sigma (insert voter S) hS) :=
          Transport.emd_triangle _ _ _
        _ ≤ A * deletionTelescopingWeight (Fintype.card V) S.card *
              optimalSocialCost d +
            A * ((Fintype.card V : ℝ) /
                ((Fintype.card V - S.card : ℕ) : ℝ) ^ 2) *
              optimalSocialCost d := add_le_add hprefix hstep'
        _ = A * deletionTelescopingWeight (Fintype.card V)
              (insert voter S).card * optimalSocialCost d := by
          rw [Finset.card_insert_of_notMem hvoter,
            deletionTelescopingWeight_succ]
          ring

/-- When at most half the voters are removed, each summand in the exact
telescoping weight is at most `4 / n`. -/
theorem deletionTelescopingWeight_le_four_mul_div
    (n k : ℕ) (hn : 0 < n) (hk : k ≤ n / 2) :
    deletionTelescopingWeight n k ≤ 4 * (k : ℝ) / n := by
  unfold deletionTelescopingWeight
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    (∑ j ∈ Finset.range k,
        (n : ℝ) / ((n - j : ℕ) : ℝ) ^ 2) ≤
        ∑ _j ∈ Finset.range k, (4 : ℝ) / n := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hjhalf : j ≤ n / 2 := (Nat.le_of_lt hjk).trans hk
      have hjn : j < n := by omega
      have hdiffNat : n ≤ 2 * (n - j) := by omega
      have hdiff : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by
        exact_mod_cast hdiffNat
      have hy : (0 : ℝ) < (n - j : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hjn
      rw [div_le_div_iff₀ (sq_pos_of_pos hy) hnR]
      nlinarith
    _ = 4 * (k : ℝ) / n := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- Equivalent `O(k/(n-k))` form of the weight bound.  The factor two comes
from `n ≤ 2(n-k)` when `k ≤ n/2`. -/
theorem deletionTelescopingWeight_le_two_mul_div_sub
    (n k : ℕ) (hn : 0 < n) (hk : k ≤ n / 2) :
    deletionTelescopingWeight n k ≤
      2 * (k : ℝ) / (n - k : ℕ) := by
  have hklt : k < n := by omega
  have hdenNat : 0 < n - k := Nat.sub_pos_of_lt hklt
  have hden : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast hdenNat
  unfold deletionTelescopingWeight
  calc
    (∑ j ∈ Finset.range k,
        (n : ℝ) / ((n - j : ℕ) : ℝ) ^ 2) ≤
        ∑ _j ∈ Finset.range k, (2 : ℝ) / (n - k : ℕ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hjn : j < n := hjk.trans hklt
      have hy : (0 : ℝ) < (n - j : ℕ) := by
        exact_mod_cast Nat.sub_pos_of_lt hjn
      have hremainNat : n - k ≤ n - j := Nat.sub_le_sub_left (Nat.le_of_lt hjk) n
      have hremain : ((n - k : ℕ) : ℝ) ≤ (n - j : ℕ) := by
        exact_mod_cast hremainNat
      have hnNat : n ≤ 2 * (n - k) := by omega
      have hnR : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
        exact_mod_cast hnNat
      rw [div_le_div_iff₀ (sq_pos_of_pos hy) hden]
      have hfirst :
          (n : ℝ) * (n - k : ℕ) ≤
            2 * ((n - k : ℕ) : ℝ) * (n - k : ℕ) :=
        mul_le_mul_of_nonneg_right hnR hden.le
      have hsquares :
          0 ≤ (((n - j : ℕ) : ℝ) - (n - k : ℕ)) *
            (((n - j : ℕ) : ℝ) + (n - k : ℕ)) :=
        mul_nonneg (sub_nonneg.mpr hremain) (by positivity)
      nlinarith
    _ = 2 * (k : ℝ) / (n - k : ℕ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- Size-fixed worst-case `k`-deletion sensitivity over explicit subsets of
`Fin n`.  The deleted profile retains the literal subtype
`{v : Fin n // v ∉ S}`. -/
def kDeletionSensitivity {C : Type v} [Fintype C] [Nonempty C]
    (F : RuleFamily.{0, v} C) (n k : ℕ) (hk : k < n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⨆ sigma : Profile (Fin n) C,
    ⨆ d : {d : ConsistentPseudoMetric sigma // 0 < optimalSocialCost d},
      ⨆ S : {S : Finset (Fin n) // S.card = k},
        normalizedKDeletionDistance F sigma d.1 S.1 (by
          rw [S.2]
          simpa using hk)

/-- A pointwise one-deletion rate `A/n`, together with anonymity, gives the
paper's exact size-fixed `k`-deletion bound. -/
theorem kDeletionSensitivity_le_telescopingWeight
    {C : Type v} [Fintype C] [Nonempty C]
    (F : RuleFamily.{0, v} C) (A : ℝ) (hA : 0 ≤ A)
    (hanon : VoterAnonymous F) (hone : OneDeletionRateBound F A)
    (n k : ℕ) (hk : k < n) :
    kDeletionSensitivity F n k hk ≤
      ENNReal.ofReal (A * deletionTelescopingWeight n k) := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [kDeletionSensitivity]
  refine iSup_le fun sigma ↦ ?_
  refine iSup_le fun d ↦ ?_
  refine iSup_le fun S ↦ ?_
  have hS : S.1.card < Fintype.card (Fin n) := by
    rw [S.2]
    simpa using hk
  have hpoint := candidateEMD_deleteSet_le_telescopingWeight
    F A hA hanon hone sigma d.1 S.1 hS
  rw [normalizedKDeletionDistance,
    extendedRatio_of_pos_denominator d.2]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ d.2).2
  simpa [S.2] using hpoint

/-- Simplified form of the `k`-deletion corollary for `k ≤ n/2`. -/
theorem kDeletionSensitivity_le_four_mul_div
    {C : Type v} [Fintype C] [Nonempty C]
    (F : RuleFamily.{0, v} C) (A : ℝ) (hA : 0 ≤ A)
    (hanon : VoterAnonymous F) (hone : OneDeletionRateBound F A)
    (n k : ℕ) (hkpos : 0 < k) (hkhalf : k ≤ n / 2) :
    kDeletionSensitivity F n k (by omega) ≤
      ENNReal.ofReal (4 * A * k / n) := by
  have hn : 0 < n := by omega
  calc
    kDeletionSensitivity F n k (by omega) ≤
        ENNReal.ofReal (A * deletionTelescopingWeight n k) :=
      kDeletionSensitivity_le_telescopingWeight
        F A hA hanon hone n k (by omega)
    _ ≤ ENNReal.ofReal (4 * A * k / n) := by
      apply ENNReal.ofReal_le_ofReal
      have hweight := deletionTelescopingWeight_le_four_mul_div n k hn hkhalf
      calc
        A * deletionTelescopingWeight n k ≤ A * (4 * (k : ℝ) / n) :=
          mul_le_mul_of_nonneg_left hweight hA
        _ = 4 * A * k / n := by ring

/-- The same simplified corollary in the common `O(k A /(n-k))` form. -/
theorem kDeletionSensitivity_le_two_mul_div_sub
    {C : Type v} [Fintype C] [Nonempty C]
    (F : RuleFamily.{0, v} C) (A : ℝ) (hA : 0 ≤ A)
    (hanon : VoterAnonymous F) (hone : OneDeletionRateBound F A)
    (n k : ℕ) (hn : 0 < n) (hkhalf : k ≤ n / 2) :
    kDeletionSensitivity F n k (by omega) ≤
      ENNReal.ofReal (2 * A * k / (n - k : ℕ)) := by
  calc
    kDeletionSensitivity F n k (by omega) ≤
        ENNReal.ofReal (A * deletionTelescopingWeight n k) :=
      kDeletionSensitivity_le_telescopingWeight
        F A hA hanon hone n k (by omega)
    _ ≤ ENNReal.ofReal (2 * A * k / (n - k : ℕ)) := by
      apply ENNReal.ofReal_le_ofReal
      have hweight :=
        deletionTelescopingWeight_le_two_mul_div_sub n k hn hkhalf
      calc
        A * deletionTelescopingWeight n k ≤
            A * (2 * (k : ℝ) / (n - k : ℕ)) :=
          mul_le_mul_of_nonneg_left hweight hA
        _ = 2 * A * k / (n - k : ℕ) := by ring

end

end MetricVoting.Sensitivity


