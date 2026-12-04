-- Prove2me | Definitions.hex_5e.hex_2b.Def_MetricVoting_LowerBounds_DeterministicSensitivity
-- name    : MetricVoting_LowerBounds_DeterministicSensitivity
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:20:16.575762+00:00
-- url     : https://prove2.me/theorems/5e2b18d6-0058-5cc1-9697-3a4ac095a641
-- title:
--   Deterministic sensitivity lower bounds
-- statement:
--   This file formalizes `prop:det-worst-case-sensitivity-lower` and
--   `prop:det-majority-sensitivity-lower`.  The definitions below are the
--   size-fixed, metric-normalized deletion sensitivities from the manuscript.
--   Deleted voter sets are retained as subtypes.

import Definitions.hex_76.hex_ed.Def_MetricVoting_LowerBounds_TwoCandidate
import Definitions.hex_28.hex_f1.Def_MetricVoting_Sensitivity_Boundary

/-!
# Deterministic sensitivity lower bounds

This file formalizes `prop:det-worst-case-sensitivity-lower` and
`prop:det-majority-sensitivity-lower`.  The definitions below are the
size-fixed, metric-normalized deletion sensitivities from the manuscript.
Deleted voter sets are retained as subtypes.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal Classical

noncomputable section

universe u

namespace DeterministicSensitivity

/-- A rule family is deterministic when every output lottery is a point mass. -/
def IsDeterministic (F : RuleFamily Bool) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] (σ : Profile V Bool),
    ∃ c : Bool, F.outcome σ = PMF.pure c

/-- Finite distortion at every finite nonempty voter type. -/
def HasFiniteDistortion (F : RuleFamily Bool) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V],
    ruleDistortion (RuleFamily.fixed (V := V) F) ≠ ⊤

/-- The strict-majority property used in
`prop:det-majority-sensitivity-lower`. -/
def SelectsStrictMajority (F : RuleFamily Bool) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] (σ : Profile V Bool) (c : Bool),
    2 * Nat.card {v : V // σ.RanksAbove v c (!c)} > Nat.card V →
      F.outcome σ = PMF.pure c

/-- There is a voter other than `v` whenever a finite voter type has at least
two elements. -/
@[reducible]
def deletionNonempty {V : Type u} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (v : V) : Nonempty {w : V // w ≠ v} := by
  rw [← Fintype.card_pos_iff]
  rw [card_subtype_ne]
  omega

/-- A fixed noncomputable finite enumeration of the remaining-voter subtype.
Using this definition in every size-changing outcome keeps the rule-family
typeclass argument definitionally stable. -/
@[reducible]
noncomputable def deletionFintype {V : Type u} [Fintype V] (v : V) :
    Fintype {w : V // w ≠ v} :=
  Fintype.ofFinite {w : V // w ≠ v}

/-- Adjoin the deleted point to the remaining-point subtype. -/
def optionDeletionEquiv {V : Type u} [DecidableEq V] (v : V) :
    Option {w : V // w ≠ v} ≃ V where
  toFun
    | none => v
    | some w => w.1
  invFun w := if h : w = v then none else some ⟨w, h⟩
  left_inv w := by
    cases w with
    | none => simp
    | some w => simp [w.2]
  right_inv w := by
    by_cases h : w = v <;> simp [h]

theorem natCard_deletion {V : Type u} [Finite V] [DecidableEq V] (v : V) :
    Nat.card {w : V // w ≠ v} = Nat.card V - 1 := by
  have hcard := Nat.card_congr (optionDeletionEquiv v)
  rw [Finite.card_option] at hcard
  omega

/-- The family output after deleting `v`; the remaining voter type is the
literal subtype `{w // w ≠ v}`. -/
def deletionOutcome {V : Type u} [Fintype V] [Nonempty V]
    (F : RuleFamily Bool) (hV : 2 ≤ Fintype.card V)
    (σ : Profile V Bool) (v : V) : Lottery Bool :=
  @F.outcome {w : V // w ≠ v} (deletionFintype v) (deletionNonempty hV v)
    inferInstance inferInstance (σ.delete v)

/-- The normalized Wasserstein movement for one voter deletion. -/
def normalizedDeletionDistance {V : Type u} [Fintype V] [Nonempty V]
    (F : RuleFamily Bool) (hV : 2 ≤ Fintype.card V)
    (σ : Profile V Bool) (d : ConsistentPseudoMetric σ) (v : V) : ENNReal :=
  extendedRatio
    (Transport.candidateEMD d (F.outcome σ) (deletionOutcome F hV σ v))
    (optimalSocialCost d)

/-- Size-fixed metric-normalized worst-case sensitivity, with the positive
optimum restriction used in the manuscript. -/
def worstCaseSensitivity (F : RuleFamily Bool) (n : ℕ) (hn : 2 ≤ n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⨆ σ : Profile (Fin n) Bool,
    ⨆ d : {d : ConsistentPseudoMetric σ // 0 < optimalSocialCost d},
      ⨆ v : Fin n, normalizedDeletionDistance F (by simpa using hn) σ d.1 v

/-- Size-fixed metric-normalized average sensitivity, with the positive
optimum restriction used in the manuscript. -/
def averageSensitivity (F : RuleFamily Bool) (n : ℕ) (hn : 2 ≤ n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⨆ σ : Profile (Fin n) Bool,
    ⨆ d : {d : ConsistentPseudoMetric σ // 0 < optimalSocialCost d},
      extendedRatio
        ((∑ v : Fin n,
          Transport.candidateEMD d.1 (F.outcome σ)
            (deletionOutcome F (by simpa using hn) σ v)) / n)
        (optimalSocialCost d.1)

/-! ## Canonical split profiles and their metric -/

/-- Coordinate placing each voter at the candidate ranked first in the chain
profile and placing `false` at `0`, `true` at `1`. -/
def splitCoordinate (n : ℕ) (t : Fin (n + 1)) (x : Fin n ⊕ Bool) : ℝ :=
  match x with
  | Sum.inl v => if v.val < t.val then 1 else 0
  | Sum.inr c => if c then 1 else 0

@[reducible]
def splitPseudoMetricSpace (n : ℕ) (t : Fin (n + 1)) :
    PseudoMetricSpace (Fin n ⊕ Bool) :=
  PseudoMetricSpace.induced (splitCoordinate n t) inferInstance

@[simp]
theorem pseudoDistance_split (n : ℕ) (t : Fin (n + 1))
    (x y : Fin n ⊕ Bool) :
    pseudoDistance (splitPseudoMetricSpace n t) x y =
      dist (splitCoordinate n t x) (splitCoordinate n t y) :=
  rfl

theorem split_consistent (n : ℕ) (t : Fin (n + 1)) :
    PseudoMetricConsistent (TwoCandidate.chainProfile n t)
      (splitPseudoMetricSpace n t) := by
  intro v a b hab
  cases a <;> cases b
  · exact (Preference.ranksAbove_irrefl _ _ hab).elim
  · rw [pseudoDistance_split, pseudoDistance_split]
    change dist (if v.val < t.val then (1 : ℝ) else 0) 0 ≤
      dist (if v.val < t.val then 1 else 0) 1
    change @LT.lt Bool
      (if v.val < t.val then TwoCandidate.reverseBoolOrder else inferInstance).toLT
      false true at hab
    by_cases h : v.val < t.val
    · rw [if_pos h] at hab
      exact ((show ¬(@LT.lt Bool TwoCandidate.reverseBoolOrder.toLT false true) by decide) hab).elim
    · norm_num [h]
  · rw [pseudoDistance_split, pseudoDistance_split]
    change dist (if v.val < t.val then (1 : ℝ) else 0) 1 ≤
      dist (if v.val < t.val then 1 else 0) 0
    change @LT.lt Bool
      (if v.val < t.val then TwoCandidate.reverseBoolOrder else inferInstance).toLT
      true false at hab
    by_cases h : v.val < t.val
    · norm_num [h]
    · rw [if_neg h] at hab
      exact ((show ¬(@LT.lt Bool (inferInstance : LinearOrder Bool).toLT true false) by decide)
        hab).elim
  · exact (Preference.ranksAbove_irrefl _ _ hab).elim

/-- The consistent pseudometric for the threshold profile. -/
def splitMetric (n : ℕ) (t : Fin (n + 1)) :
    ConsistentPseudoMetric (TwoCandidate.chainProfile n t) where
  space := splitPseudoMetricSpace n t
  consistent := split_consistent n t

@[simp]
theorem split_candidateDistance_false_true (n : ℕ) (t : Fin (n + 1)) :
    (splitMetric n t).candidateDistance false true = 1 := by
  change pseudoDistance (splitPseudoMetricSpace n t) (Sum.inr false) (Sum.inr true) = 1
  rw [pseudoDistance_split]
  norm_num [splitCoordinate]

@[simp]
theorem split_voterCandidateDistance_false (n : ℕ) (t : Fin (n + 1))
    (v : Fin n) :
    (splitMetric n t).voterCandidateDistance v false =
      if v.val < t.val then 1 else 0 := by
  change pseudoDistance (splitPseudoMetricSpace n t) (Sum.inl v) (Sum.inr false) = _
  rw [pseudoDistance_split]
  by_cases h : v.val < t.val <;> simp [splitCoordinate, h]

@[simp]
theorem split_voterCandidateDistance_true (n : ℕ) (t : Fin (n + 1))
    (v : Fin n) :
    (splitMetric n t).voterCandidateDistance v true =
      if v.val < t.val then 0 else 1 := by
  by_cases h : v.val < t.val <;>
    change pseudoDistance (splitPseudoMetricSpace n t) (Sum.inl v) (Sum.inr true) = _ <;>
    rw [pseudoDistance_split] <;>
    simp [splitCoordinate, h]

/-- The voters below a threshold are canonically `Fin t`. -/
def belowThresholdEquiv (n : ℕ) (t : Fin (n + 1)) :
    {v : Fin n // v.val < t.val} ≃ Fin t.val where
  toFun v := ⟨v.1.val, v.2⟩
  invFun j :=
    ⟨⟨j.val, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ t.2)⟩, j.2⟩
  left_inv v := by ext; rfl
  right_inv j := by ext; rfl

theorem card_below_threshold (n : ℕ) (t : Fin (n + 1)) :
    (Finset.univ.filter (fun v : Fin n ↦ v.val < t.val)).card = t.val := by
  rw [← Fintype.card_subtype]
  simpa using Fintype.card_congr (belowThresholdEquiv n t)

theorem sum_below_threshold (n : ℕ) (t : Fin (n + 1)) :
    ∑ v : Fin n, (if v.val < t.val then (1 : ℝ) else 0) = t.val := by
  classical
  rw [← Finset.sum_filter]
  simp [card_below_threshold n t]

theorem sum_not_below_threshold (n : ℕ) (t : Fin (n + 1)) :
    ∑ v : Fin n, (if v.val < t.val then (0 : ℝ) else 1) = n - t.val := by
  have hsum :
      (∑ v : Fin n, (if v.val < t.val then (1 : ℝ) else 0)) +
          (∑ v : Fin n, (if v.val < t.val then (0 : ℝ) else 1)) = n := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _v : Fin n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro v _hv
        split <;> norm_num
      _ = n := by simp
  linarith [hsum, sum_below_threshold n t]

@[simp]
theorem split_candidateSocialCost_false (n : ℕ) [Nonempty (Fin n)] (_hn : 0 < n)
    (t : Fin (n + 1)) :
    candidateSocialCost (splitMetric n t) false = (t.val : ℝ) / n := by
  unfold candidateSocialCost
  rw [show Fintype.card (Fin n) = n by simp]
  simp_rw [split_voterCandidateDistance_false]
  rw [sum_below_threshold n t]

@[simp]
theorem split_candidateSocialCost_true (n : ℕ) [Nonempty (Fin n)] (_hn : 0 < n)
    (t : Fin (n + 1)) :
    candidateSocialCost (splitMetric n t) true = ((n - t.val : ℕ) : ℝ) / n := by
  unfold candidateSocialCost
  rw [show Fintype.card (Fin n) = n by simp]
  simp_rw [split_voterCandidateDistance_true]
  rw [sum_not_below_threshold n t]
  have ht : t.val ≤ n := Nat.le_of_lt_succ t.2
  rw [Nat.cast_sub ht]

/-- Exact optimum of the two-location threshold instance. -/
theorem split_optimalSocialCost (n : ℕ) [Nonempty (Fin n)] (hn : 0 < n)
    (t : Fin (n + 1)) :
    optimalSocialCost (splitMetric n t) =
      min ((t.val : ℝ) / n) (((n - t.val : ℕ) : ℝ) / n) := by
  apply le_antisymm
  · rcases le_total ((t.val : ℝ) / n) (((n - t.val : ℕ) : ℝ) / n) with h | h
    · rw [min_eq_left h]
      rw [← split_candidateSocialCost_false n hn t]
      exact optimalSocialCost_le (splitMetric n t) false
    · rw [min_eq_right h]
      rw [← split_candidateSocialCost_true n hn t]
      exact optimalSocialCost_le (splitMetric n t) true
  · obtain ⟨c, hc⟩ := exists_optimalCandidate (splitMetric n t)
    rw [← hc]
    cases c
    · rw [split_candidateSocialCost_false n hn t]
      exact min_le_left _ _
    · rw [split_candidateSocialCost_true n hn t]
      exact min_le_right _ _

theorem split_optimalSocialCost_pos (n : ℕ) [Nonempty (Fin n)] (hn : 0 < n)
    (t : Fin (n + 1)) (ht0 : 0 < t.val) (htn : t.val < n) :
    0 < optimalSocialCost (splitMetric n t) := by
  rw [split_optimalSocialCost n hn t, lt_min_iff]
  constructor
  · positivity
  · have : 0 < n - t.val := Nat.sub_pos_of_lt htn
    positivity

theorem split_optimalSocialCost_le_half (n : ℕ) [Nonempty (Fin n)] (hn : 0 < n)
    (t : Fin (n + 1)) :
    optimalSocialCost (splitMetric n t) ≤ (1 : ℝ) / 2 := by
  rw [split_optimalSocialCost n hn t]
  let x : ℝ := (t.val : ℝ) / n
  let y : ℝ := ((n - t.val : ℕ) : ℝ) / n
  have ht : t.val ≤ n := Nat.le_of_lt_succ t.2
  have hsum : x + y = 1 := by
    dsimp [x, y]
    rw [Nat.cast_sub ht]
    field_simp
    ring
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]
    linarith
  · rw [min_eq_right hyx]
    linarith

/-- EMD for a split metric is absolute mass displacement, because the two
candidates are at distance one. -/
theorem split_candidateEMD (n : ℕ) (t : Fin (n + 1)) (p q : Lottery Bool) :
    Transport.candidateEMD (splitMetric n t) p q =
      |Lottery.realMass p true - Lottery.realMass q true| := by
  letI : PseudoMetricSpace Bool := Transport.candidatePseudoMetric (splitMetric n t)
  unfold Transport.candidateEMD
  rw [Transport.emd_bool]
  have hdist : dist false true = 1 := by
    exact split_candidateDistance_false_true n t
  rw [hdist, mul_one]
  rfl

theorem split_candidateEMD_pure_ne (n : ℕ) (t : Fin (n + 1))
    {a b : Bool} (hab : a ≠ b) :
    Transport.candidateEMD (splitMetric n t) (PMF.pure a) (PMF.pure b) = 1 := by
  rw [split_candidateEMD]
  cases a <;> cases b <;> simp_all [Lottery.realMass]

theorem split_candidateEMD_nonneg (n : ℕ) (t : Fin (n + 1))
    (p q : Lottery Bool) :
    0 ≤ Transport.candidateEMD (splitMetric n t) p q := by
  rw [split_candidateEMD]
  positivity

theorem split_candidateEMD_symm (n : ℕ) (t : Fin (n + 1))
    (p q : Lottery Bool) :
    Transport.candidateEMD (splitMetric n t) p q =
      Transport.candidateEMD (splitMetric n t) q p := by
  rw [split_candidateEMD, split_candidateEMD, abs_sub_comm]

theorem split_candidateEMD_threshold_independent (n : ℕ)
    (s t : Fin (n + 1)) (p q : Lottery Bool) :
    Transport.candidateEMD (splitMetric n s) p q =
      Transport.candidateEMD (splitMetric n t) p q := by
  rw [split_candidateEMD, split_candidateEMD]

/-- P106: the Wasserstein triangle inequality with the common deleted-profile
lottery inserted between two endpoint lotteries. -/
theorem split_candidateEMD_triangle (n : ℕ) (t : Fin (n + 1))
    (p q r : Lottery Bool) :
    Transport.candidateEMD (splitMetric n t) p r ≤
      Transport.candidateEMD (splitMetric n t) p q +
        Transport.candidateEMD (splitMetric n t) q r := by
  rw [split_candidateEMD, split_candidateEMD, split_candidateEMD]
  exact abs_sub_le _ _ _

/-- P107: if the two endpoint lotteries are one unit apart, at least one of
their distances to the common deleted-profile lottery is at least `1/2`. -/
theorem split_candidateEMD_one_forces_half (n : ℕ) (t : Fin (n + 1))
    (p q r : Lottery Bool)
    (hone : Transport.candidateEMD (splitMetric n t) p r = 1) :
    (1 : ℝ) / 2 ≤ Transport.candidateEMD (splitMetric n t) p q ∨
      (1 : ℝ) / 2 ≤ Transport.candidateEMD (splitMetric n t) q r := by
  have htriangle := split_candidateEMD_triangle n t p q r
  rw [hone] at htriangle
  by_contra h
  push Not at h
  linarith

/-- Adjacent chain profiles have literally the same deletion profile after
removing the voter at which the threshold moves. -/
theorem chainProfile_delete_adjacent_eq (n : ℕ) (t : Fin n) :
    (TwoCandidate.chainProfile n t.castSucc).delete t =
      (TwoCandidate.chainProfile n t.succ).delete t := by
  funext w
  change (if w.1.val < t.val then TwoCandidate.reverseBoolOrder else inferInstance) =
    (if w.1.val < t.val + 1 then TwoCandidate.reverseBoolOrder else inferInstance)
  have hiff : w.1.val < t.val ↔ w.1.val < t.val + 1 := by
    omega
  exact if_congr hiff rfl rfl

theorem deletionOutcome_chain_adjacent_eq
    (n : ℕ) [Nonempty (Fin n)] (hn : 2 ≤ n) (F : RuleFamily Bool)
    (t : Fin n) :
    deletionOutcome F (by simpa using hn)
        (TwoCandidate.chainProfile n t.castSucc) t =
      deletionOutcome F (by simpa using hn)
        (TwoCandidate.chainProfile n t.succ) t := by
  unfold deletionOutcome
  congr 1
  exact chainProfile_delete_adjacent_eq n t

theorem chain_ranks_true_iff (n : ℕ) (t : Fin (n + 1)) (v : Fin n) :
    (TwoCandidate.chainProfile n t).RanksAbove v true false ↔ v.val < t.val := by
  change @LT.lt Bool
    (if v.val < t.val then TwoCandidate.reverseBoolOrder else inferInstance).toLT
    true false ↔ v.val < t.val
  by_cases h : v.val < t.val
  · rw [if_pos h]
    constructor
    · intro _; exact h
    · intro _; decide
  · rw [if_neg h]
    constructor
    · intro hlt
      exact ((show ¬(@LT.lt Bool (inferInstance : LinearOrder Bool).toLT true false) by
        decide) hlt).elim
    · intro hv
      exact (h hv).elim

theorem chain_ranks_false_iff (n : ℕ) (t : Fin (n + 1)) (v : Fin n) :
    (TwoCandidate.chainProfile n t).RanksAbove v false true ↔ ¬v.val < t.val := by
  change @LT.lt Bool
    (if v.val < t.val then TwoCandidate.reverseBoolOrder else inferInstance).toLT
    false true ↔ ¬v.val < t.val
  by_cases h : v.val < t.val
  · rw [if_pos h]
    constructor
    · intro hlt
      exact ((show ¬(@LT.lt Bool TwoCandidate.reverseBoolOrder.toLT false true) by
        decide) hlt).elim
    · intro hn
      exact (hn h).elim
  · rw [if_neg h]
    constructor
    · intro _; exact h
    · intro _; decide

theorem card_chain_ranks_true (n : ℕ) (t : Fin (n + 1)) :
    (Finset.univ.filter (fun v : Fin n ↦
      (TwoCandidate.chainProfile n t).RanksAbove v true false)).card = t.val := by
  have hfilter :
      Finset.univ.filter (fun v : Fin n ↦
        (TwoCandidate.chainProfile n t).RanksAbove v true false) =
      Finset.univ.filter (fun v : Fin n ↦ v.val < t.val) := by
    ext v
    simp [chain_ranks_true_iff]
  rw [hfilter, card_below_threshold]

theorem card_chain_ranks_false (n : ℕ) (t : Fin (n + 1)) :
    (Finset.univ.filter (fun v : Fin n ↦
      (TwoCandidate.chainProfile n t).RanksAbove v false true)).card = n - t.val := by
  have hfilters :
      Finset.univ.filter (fun v : Fin n ↦
        ¬v.val < t.val) =
      Finset.univ.filter (fun v : Fin n ↦
        (TwoCandidate.chainProfile n t).RanksAbove v false true) := by
    ext v
    simp [chain_ranks_false_iff]
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun v : Fin n ↦ v.val < t.val)
  rw [card_below_threshold n t, hfilters] at hpartition
  simp only [Finset.card_univ, Fintype.card_fin] at hpartition
  omega

/-- Deleting an element outside a finite predicate leaves the predicate's
cardinality unchanged. -/
def filteredDeletionEquiv {V : Type u} [Fintype V] (p : V → Prop)
    [DecidablePred p] (v : V) (hv : ¬p v) :
    {w : {u : V // u ≠ v} // p w.1} ≃ {u : V // p u} where
  toFun w := ⟨w.1.1, w.2⟩
  invFun w := ⟨⟨w.1, fun hw ↦ hv (hw ▸ w.2)⟩, w.2⟩
  left_inv w := by ext; rfl
  right_inv w := by ext; rfl

theorem card_filter_deletion_of_not {V : Type u} [Fintype V]
    (p : V → Prop) [DecidablePred p] (v : V) (hv : ¬p v) :
    (Finset.univ.filter (fun w : {u : V // u ≠ v} ↦ p w.1)).card =
      (Finset.univ.filter p).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (filteredDeletionEquiv p v hv)

/-- P109: a split-instance deletion movement of at least `1/2`, divided by
the split optimum (which is at most `1/2`), has normalized ratio at least one. -/
theorem split_witness_normalized_ratio_ge_one
    (n : ℕ) [Nonempty (Fin n)] (hn : 2 ≤ n) (F : RuleFamily Bool)
    (s : Fin (n + 1)) (hs0 : 0 < s.val) (hsn : s.val < n) (v : Fin n)
    (hmove : (1 : ℝ) / 2 ≤
      Transport.candidateEMD (splitMetric n s)
        (F.outcome (TwoCandidate.chainProfile n s))
        (deletionOutcome F (by simpa using hn)
          (TwoCandidate.chainProfile n s) v)) :
    1 ≤
      Transport.candidateEMD (splitMetric n s)
          (F.outcome (TwoCandidate.chainProfile n s))
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n s) v) /
        optimalSocialCost (splitMetric n s) := by
  have hn0 : 0 < n := by omega
  have hopt : 0 < optimalSocialCost (splitMetric n s) :=
    split_optimalSocialCost_pos n hn0 s hs0 hsn
  have hoptLe : optimalSocialCost (splitMetric n s) ≤ (1 : ℝ) / 2 :=
    split_optimalSocialCost_le_half n hn0 s
  apply (le_div_iff₀ hopt).2
  simpa only [one_mul] using hoptLe.trans hmove

/-- A single positive-optimum split instance lower-bounds the supremum in
worst-case sensitivity. -/
theorem worstCase_lower_of_split_witness
    (n : ℕ) [Nonempty (Fin n)] (hn : 2 ≤ n) (F : RuleFamily Bool)
    (s : Fin (n + 1)) (hs0 : 0 < s.val) (hsn : s.val < n) (v : Fin n)
    (hmove : (1 : ℝ) / 2 ≤
      Transport.candidateEMD (splitMetric n s)
        (F.outcome (TwoCandidate.chainProfile n s))
        (deletionOutcome F (by simpa using hn)
          (TwoCandidate.chainProfile n s) v)) :
    1 ≤ worstCaseSensitivity F n hn := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let σ : Profile (Fin n) Bool := TwoCandidate.chainProfile n s
  let d : ConsistentPseudoMetric σ := splitMetric n s
  have hn0 : 0 < n := by omega
  have hopt : 0 < optimalSocialCost d := by
    exact split_optimalSocialCost_pos n hn0 s hs0 hsn
  have hratio : 1 ≤
      Transport.candidateEMD d (F.outcome σ)
        (deletionOutcome F (by simpa using hn) σ v) /
          optimalSocialCost d := by
    exact split_witness_normalized_ratio_ge_one n hn F s hs0 hsn v hmove
  unfold worstCaseSensitivity
  refine le_iSup_of_le σ ?_
  refine le_iSup_of_le ⟨d, hopt⟩ ?_
  refine le_iSup_of_le v ?_
  unfold normalizedDeletionDistance
  rw [extendedRatio_of_pos_denominator hopt, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hratio

/-- Finite distortion forces the family output after deletion to remain the
point mass selected by a unanimous remaining electorate. -/
theorem deletionOutcome_eq_pure_of_unanimous
    {V : Type u} [Fintype V] [Nonempty V]
    (F : RuleFamily Bool) (hfinite : HasFiniteDistortion F)
    (hV : 2 ≤ Fintype.card V) (σ : Profile V Bool) (v : V)
    (a b : Bool) (hab : a ≠ b)
    (hunanimous : ∀ w : {u : V // u ≠ v}, (σ.delete v).RanksAbove w a b) :
    deletionOutcome F hV σ v = PMF.pure a := by
  letI : Fintype {u : V // u ≠ v} := deletionFintype v
  letI : Nonempty {u : V // u ≠ v} := deletionNonempty hV v
  have hf : ruleDistortion
      (RuleFamily.fixed (V := {u : V // u ≠ v}) F) ≠ ⊤ := hfinite
  unfold deletionOutcome
  exact TwoCandidate.unanimity_from_finite_distortion
    (RuleFamily.fixed (V := {u : V // u ≠ v}) F) hf
    a b hab (fun c ↦ by cases a <;> cases b <;> cases c <;> simp_all)
    (σ.delete v) hunanimous

/-- `prop:det-worst-case-sensitivity-lower`: the first change on the canonical
two-candidate chain yields an internal positive-optimum deletion instance with
normalized movement at least one. -/
theorem deterministic_worstCase_lower
    (n : ℕ) (hn : 2 ≤ n) (F : RuleFamily Bool)
    (hdet : IsDeterministic F) (hfinite : HasFiniteDistortion F) :
    1 ≤ worstCaseSensitivity F n hn := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let winner : Fin (n + 1) → Bool := fun s ↦
    Classical.choose (hdet (TwoCandidate.chainProfile n s))
  have hout (s : Fin (n + 1)) :
      F.outcome (TwoCandidate.chainProfile n s) = PMF.pure (winner s) := by
    exact Classical.choose_spec (hdet (TwoCandidate.chainProfile n s))
  have hfiniteN : ruleDistortion
      (RuleFamily.fixed (V := Fin n) F) ≠ ⊤ := hfinite
  have hfalseOut :
      F.outcome (TwoCandidate.chainProfile n 0) = PMF.pure false := by
    exact TwoCandidate.unanimity_from_finite_distortion
      (RuleFamily.fixed (V := Fin n) F) hfiniteN false true (by decide)
      (fun c ↦ by cases c <;> simp) (TwoCandidate.chainProfile n 0)
      (TwoCandidate.chainProfile_zero_unanimous n)
  have htrueOut :
      F.outcome (TwoCandidate.chainProfile n (Fin.last n)) = PMF.pure true := by
    exact TwoCandidate.unanimity_from_finite_distortion
      (RuleFamily.fixed (V := Fin n) F) hfiniteN true false (by decide)
      (fun c ↦ by cases c <;> simp) (TwoCandidate.chainProfile n (Fin.last n))
      (TwoCandidate.chainProfile_last_unanimous n)
  have hfalse : winner 0 = false :=
    TwoCandidate.pure_injective ((hout 0).symm.trans hfalseOut)
  have htrue : winner (Fin.last n) = true :=
    TwoCandidate.pure_injective ((hout (Fin.last n)).symm.trans htrueOut)
  have hend : winner 0 ≠ winner (Fin.last n) := by simp [hfalse, htrue]
  obtain ⟨t, htchange⟩ :=
    TwoCandidate.exists_adjacent_ne_of_endpoints_ne winner hend
  have hdelEq := deletionOutcome_chain_adjacent_eq n hn F t
  have h01 :
      Transport.candidateEMD (splitMetric n t.castSucc)
        (F.outcome (TwoCandidate.chainProfile n t.castSucc))
        (F.outcome (TwoCandidate.chainProfile n t.succ)) = 1 := by
    rw [hout, hout]
    exact split_candidateEMD_pure_ne n t.castSucc htchange
  have htriangle :
      Transport.candidateEMD (splitMetric n t.castSucc)
          (F.outcome (TwoCandidate.chainProfile n t.castSucc))
          (F.outcome (TwoCandidate.chainProfile n t.succ)) ≤
        Transport.candidateEMD (splitMetric n t.castSucc)
          (F.outcome (TwoCandidate.chainProfile n t.castSucc))
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.castSucc) t) +
        Transport.candidateEMD (splitMetric n t.castSucc)
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.castSucc) t)
          (F.outcome (TwoCandidate.chainProfile n t.succ)) := by
    rw [split_candidateEMD, split_candidateEMD, split_candidateEMD]
    exact abs_sub_le _ _ _
  have hsecond :
      Transport.candidateEMD (splitMetric n t.castSucc)
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.castSucc) t)
          (F.outcome (TwoCandidate.chainProfile n t.succ)) =
        Transport.candidateEMD (splitMetric n t.succ)
          (F.outcome (TwoCandidate.chainProfile n t.succ))
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.succ) t) := by
    calc
      _ = Transport.candidateEMD (splitMetric n t.castSucc)
          (F.outcome (TwoCandidate.chainProfile n t.succ))
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.castSucc) t) :=
        split_candidateEMD_symm n t.castSucc _ _
      _ = Transport.candidateEMD (splitMetric n t.succ)
          (F.outcome (TwoCandidate.chainProfile n t.succ))
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.castSucc) t) :=
        split_candidateEMD_threshold_independent n t.castSucc t.succ _ _
      _ = _ := by rw [hdelEq]
  have hsum :
      (1 : ℝ) ≤
        Transport.candidateEMD (splitMetric n t.castSucc)
          (F.outcome (TwoCandidate.chainProfile n t.castSucc))
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.castSucc) t) +
        Transport.candidateEMD (splitMetric n t.succ)
          (F.outcome (TwoCandidate.chainProfile n t.succ))
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.succ) t) := by
    rw [← hsecond, ← h01]
    exact htriangle
  by_cases ht0 : t.val = 0
  · have htZero : t.castSucc = (0 : Fin (n + 1)) := Fin.ext ht0
    have hp0 : F.outcome (TwoCandidate.chainProfile n t.castSucc) = PMF.pure false := by
      rw [htZero]
      exact hfalseOut
    have hq0 : deletionOutcome F (by simpa using hn)
        (TwoCandidate.chainProfile n t.castSucc) t = PMF.pure false := by
      apply deletionOutcome_eq_pure_of_unanimous F hfinite (by simpa using hn)
        (TwoCandidate.chainProfile n t.castSucc) t false true (by decide)
      intro w
      rw [Profile.ranksAbove_delete, htZero]
      exact TwoCandidate.chainProfile_zero_unanimous n w.1
    have hD0 :
        Transport.candidateEMD (splitMetric n t.castSucc)
          (F.outcome (TwoCandidate.chainProfile n t.castSucc))
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.castSucc) t) = 0 := by
      rw [hp0, hq0, split_candidateEMD]
      simp [Lottery.realMass]
    have hD1 : (1 : ℝ) / 2 ≤
        Transport.candidateEMD (splitMetric n t.succ)
          (F.outcome (TwoCandidate.chainProfile n t.succ))
          (deletionOutcome F (by simpa using hn)
            (TwoCandidate.chainProfile n t.succ) t) := by
      linarith
    refine worstCase_lower_of_split_witness
      (n := n) (hn := hn) (F := F) (s := t.succ) (v := t) ?_ ?_ ?_
    · simp
    · change t.val + 1 < n
      omega
    · exact hD1
  · by_cases htlast : t.val + 1 = n
    · have htLast : t.succ = Fin.last n := Fin.ext htlast
      have hp1 : F.outcome (TwoCandidate.chainProfile n t.succ) = PMF.pure true := by
        rw [htLast]
        exact htrueOut
      have hq1 : deletionOutcome F (by simpa using hn)
          (TwoCandidate.chainProfile n t.succ) t = PMF.pure true := by
        apply deletionOutcome_eq_pure_of_unanimous F hfinite (by simpa using hn)
          (TwoCandidate.chainProfile n t.succ) t true false (by decide)
        intro w
        rw [Profile.ranksAbove_delete, htLast]
        exact TwoCandidate.chainProfile_last_unanimous n w.1
      have hD1 :
          Transport.candidateEMD (splitMetric n t.succ)
            (F.outcome (TwoCandidate.chainProfile n t.succ))
            (deletionOutcome F (by simpa using hn)
              (TwoCandidate.chainProfile n t.succ) t) = 0 := by
        rw [hp1, hq1, split_candidateEMD]
        simp [Lottery.realMass]
      have hD0 : (1 : ℝ) / 2 ≤
          Transport.candidateEMD (splitMetric n t.castSucc)
            (F.outcome (TwoCandidate.chainProfile n t.castSucc))
            (deletionOutcome F (by simpa using hn)
              (TwoCandidate.chainProfile n t.castSucc) t) := by
        linarith
      refine worstCase_lower_of_split_witness
        (n := n) (hn := hn) (F := F) (s := t.castSucc) (v := t) ?_ ?_ ?_
      · change 0 < t.val
        omega
      · exact t.isLt
      · exact hD0
    · by_cases hD0 : (1 : ℝ) / 2 ≤
          Transport.candidateEMD (splitMetric n t.castSucc)
            (F.outcome (TwoCandidate.chainProfile n t.castSucc))
            (deletionOutcome F (by simpa using hn)
              (TwoCandidate.chainProfile n t.castSucc) t)
      · refine worstCase_lower_of_split_witness
          (n := n) (hn := hn) (F := F) (s := t.castSucc) (v := t) ?_ ?_ ?_
        · change 0 < t.val
          omega
        · exact t.isLt
        · exact hD0
      · have hD1 : (1 : ℝ) / 2 ≤
            Transport.candidateEMD (splitMetric n t.succ)
              (F.outcome (TwoCandidate.chainProfile n t.succ))
              (deletionOutcome F (by simpa using hn)
                (TwoCandidate.chainProfile n t.succ) t) := by
          linarith
        refine worstCase_lower_of_split_witness
          (n := n) (hn := hn) (F := F) (s := t.succ) (v := t) ?_ ?_ ?_
        · simp
        · change t.val + 1 < n
          omega
        · exact hD1

/-- The threshold with exactly `r` voters on each side of the two-candidate
split instance. -/
def balancedThreshold (r : ℕ) : Fin (2 * r + 1) :=
  ⟨r, by omega⟩

@[simp]
theorem balancedThreshold_val (r : ℕ) : (balancedThreshold r).val = r :=
  rfl

/-- P110: the two-location metric on the balanced `2r`-voter profile has
optimal social cost exactly `1/2`. -/
theorem balanced_split_optimalSocialCost
    (r : ℕ) [Nonempty (Fin (2 * r))] (hr : 1 ≤ r) :
    optimalSocialCost (splitMetric (2 * r) (balancedThreshold r)) =
      (1 : ℝ) / 2 := by
  rw [split_optimalSocialCost (2 * r) (by omega) (balancedThreshold r)]
  change min ((r : ℝ) / (2 * r : ℕ))
    (((2 * r - r : ℕ) : ℝ) / (2 * r : ℕ)) = (1 : ℝ) / 2
  rw [show 2 * r - r = r by omega, min_self]
  norm_num [Nat.cast_mul]
  field_simp

/-- P111: `r` unit-movement deletions on the balanced `2r`-voter instance,
averaged and normalized by its optimum, contribute exactly one. -/
theorem balanced_normalized_deletion_contribution
    (r : ℕ) [Nonempty (Fin (2 * r))] (hr : 1 ≤ r) :
    ((1 : ℝ) / (2 * r : ℕ)) *
        ((r : ℝ) /
          optimalSocialCost (splitMetric (2 * r) (balancedThreshold r))) = 1 := by
  rw [balanced_split_optimalSocialCost r hr]
  norm_num [Nat.cast_mul]
  field_simp

private theorem deletion_true_majority_of_balanced
    (r : ℕ) [Nonempty (Fin (2 * r))] (hr : 1 ≤ r) (F : RuleFamily Bool)
    (hmajority : SelectsStrictMajority F)
    (t : Fin (2 * r + 1)) (ht : t.val = r)
    (v : Fin (2 * r)) (hv : ¬v.val < r) :
    deletionOutcome F (by simp; omega) (TwoCandidate.chainProfile (2 * r) t) v =
      PMF.pure true := by
  letI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  letI : Fintype {w : Fin (2 * r) // w ≠ v} := deletionFintype v
  letI : Nonempty {w : Fin (2 * r) // w ≠ v} := deletionNonempty (by simp; omega) v
  have hvnot :
      ¬(TwoCandidate.chainProfile (2 * r) t).RanksAbove v true false := by
    rw [chain_ranks_true_iff, ht]
    exact hv
  have hcard :
      Nat.card {w : {u : Fin (2 * r) // u ≠ v} //
        ((TwoCandidate.chainProfile (2 * r) t).delete v).RanksAbove w true false} = r := by
    calc
      _ = Nat.card {u : Fin (2 * r) //
          (TwoCandidate.chainProfile (2 * r) t).RanksAbove u true false} := by
        exact Nat.card_congr (filteredDeletionEquiv
          (fun u : Fin (2 * r) ↦
            (TwoCandidate.chainProfile (2 * r) t).RanksAbove u true false) v hvnot)
      _ = Fintype.card {u : Fin (2 * r) //
          (TwoCandidate.chainProfile (2 * r) t).RanksAbove u true false} :=
        Nat.card_eq_fintype_card
      _ = (Finset.univ.filter (fun u : Fin (2 * r) ↦
          (TwoCandidate.chainProfile (2 * r) t).RanksAbove u true false)).card :=
        Fintype.card_subtype _
      _ = r := by rw [card_chain_ranks_true, ht]
  have hstrict :
      2 * Nat.card {w : {u : Fin (2 * r) // u ≠ v} //
        ((TwoCandidate.chainProfile (2 * r) t).delete v).RanksAbove w true (!true)} >
        Nat.card {u : Fin (2 * r) // u ≠ v} := by
    change 2 * Nat.card {w : {u : Fin (2 * r) // u ≠ v} //
      ((TwoCandidate.chainProfile (2 * r) t).delete v).RanksAbove w true false} > _
    rw [hcard, natCard_deletion, Nat.card_fin]
    omega
  unfold deletionOutcome
  exact @hmajority {u : Fin (2 * r) // u ≠ v} (deletionFintype v)
    (deletionNonempty (by simp; omega) v)
    ((TwoCandidate.chainProfile (2 * r) t).delete v) true hstrict

private theorem deletion_false_majority_of_balanced
    (r : ℕ) [Nonempty (Fin (2 * r))] (hr : 1 ≤ r) (F : RuleFamily Bool)
    (hmajority : SelectsStrictMajority F)
    (t : Fin (2 * r + 1)) (ht : t.val = r)
    (v : Fin (2 * r)) (hv : v.val < r) :
    deletionOutcome F (by simp; omega) (TwoCandidate.chainProfile (2 * r) t) v =
      PMF.pure false := by
  letI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  letI : Fintype {w : Fin (2 * r) // w ≠ v} := deletionFintype v
  letI : Nonempty {w : Fin (2 * r) // w ≠ v} := deletionNonempty (by simp; omega) v
  have hvnot :
      ¬(TwoCandidate.chainProfile (2 * r) t).RanksAbove v false true := by
    rw [chain_ranks_false_iff, ht]
    simp only [not_not]
    exact hv
  have hcard :
      Nat.card {w : {u : Fin (2 * r) // u ≠ v} //
        ((TwoCandidate.chainProfile (2 * r) t).delete v).RanksAbove w false true} = r := by
    calc
      _ = Nat.card {u : Fin (2 * r) //
          (TwoCandidate.chainProfile (2 * r) t).RanksAbove u false true} := by
        exact Nat.card_congr (filteredDeletionEquiv
          (fun u : Fin (2 * r) ↦
            (TwoCandidate.chainProfile (2 * r) t).RanksAbove u false true) v hvnot)
      _ = Fintype.card {u : Fin (2 * r) //
          (TwoCandidate.chainProfile (2 * r) t).RanksAbove u false true} :=
        Nat.card_eq_fintype_card
      _ = (Finset.univ.filter (fun u : Fin (2 * r) ↦
          (TwoCandidate.chainProfile (2 * r) t).RanksAbove u false true)).card :=
        Fintype.card_subtype _
      _ = r := by rw [card_chain_ranks_false, ht]; omega
  have hstrict :
      2 * Nat.card {w : {u : Fin (2 * r) // u ≠ v} //
        ((TwoCandidate.chainProfile (2 * r) t).delete v).RanksAbove w false (!false)} >
        Nat.card {u : Fin (2 * r) // u ≠ v} := by
    change 2 * Nat.card {w : {u : Fin (2 * r) // u ≠ v} //
      ((TwoCandidate.chainProfile (2 * r) t).delete v).RanksAbove w false true} > _
    rw [hcard, natCard_deletion, Nat.card_fin]
    omega
  unfold deletionOutcome
  exact @hmajority {u : Fin (2 * r) // u ≠ v} (deletionFintype v)
    (deletionNonempty (by simp; omega) v)
    ((TwoCandidate.chainProfile (2 * r) t).delete v) false hstrict

theorem deterministic_strictMajority_average_lower
    (r : ℕ) (hr : 1 ≤ r) (F : RuleFamily Bool)
    (hdet : IsDeterministic F) (_hfinite : HasFiniteDistortion F)
    (hmajority : SelectsStrictMajority F) :
    1 ≤ averageSensitivity F (2 * r) (by omega) := by
  letI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  let t : Fin (2 * r + 1) := ⟨r, by omega⟩
  let σ : Profile (Fin (2 * r)) Bool := TwoCandidate.chainProfile (2 * r) t
  let d : ConsistentPseudoMetric σ := splitMetric (2 * r) t
  obtain ⟨c, hc⟩ := hdet σ
  have hsum :
      (r : ℝ) ≤ ∑ v : Fin (2 * r),
        Transport.candidateEMD d (F.outcome σ)
          (deletionOutcome F (by simp; omega) σ v) := by
    cases c with
    | false =>
        calc
          (r : ℝ) = ∑ v : Fin (2 * r),
              (if v.val < r then (0 : ℝ) else 1) := by
                have hs := sum_not_below_threshold (2 * r) t
                dsimp [t] at hs
                rw [Nat.cast_mul] at hs
                ring_nf at hs
                exact hs.symm
          _ ≤ ∑ v : Fin (2 * r),
              Transport.candidateEMD d (F.outcome σ)
                (deletionOutcome F (by simp; omega) σ v) := by
            apply Finset.sum_le_sum
            intro v _hv
            by_cases hv : v.val < r
            · rw [if_pos hv]
              exact split_candidateEMD_nonneg (2 * r) t _ _
            · rw [if_neg hv]
              have hdel := deletion_true_majority_of_balanced r hr F hmajority t rfl v hv
              rw [hc, hdel]
              exact le_of_eq (split_candidateEMD_pure_ne (2 * r) t (by decide)).symm
    | true =>
        calc
          (r : ℝ) = ∑ v : Fin (2 * r),
              (if v.val < r then (1 : ℝ) else 0) := by
                have hs := sum_below_threshold (2 * r) t
                dsimp [t] at hs
                exact hs.symm
          _ ≤ ∑ v : Fin (2 * r),
              Transport.candidateEMD d (F.outcome σ)
                (deletionOutcome F (by simp; omega) σ v) := by
            apply Finset.sum_le_sum
            intro v _hv
            by_cases hv : v.val < r
            · rw [if_pos hv]
              have hdel := deletion_false_majority_of_balanced r hr F hmajority t rfl v hv
              rw [hc, hdel]
              exact le_of_eq (split_candidateEMD_pure_ne (2 * r) t (by decide)).symm
            · rw [if_neg hv]
              exact split_candidateEMD_nonneg (2 * r) t _ _
  have hopt : optimalSocialCost d = (1 : ℝ) / 2 := by
    dsimp [d, σ]
    rw [split_optimalSocialCost (2 * r) (by omega) t]
    change min ((r : ℝ) / (2 * r : ℕ))
      (((2 * r - r : ℕ) : ℝ) / (2 * r : ℕ)) = (1 : ℝ) / 2
    rw [show 2 * r - r = r by omega, min_self]
    norm_num [Nat.cast_mul]
    field_simp
  have hoptPos : 0 < optimalSocialCost d := by rw [hopt]; norm_num
  have hden : 0 < ((2 * r : ℕ) : ℝ) := by positivity
  have havg : (1 : ℝ) / 2 ≤
      (∑ v : Fin (2 * r),
        Transport.candidateEMD d (F.outcome σ)
          (deletionOutcome F (by simp; omega) σ v)) / (2 * r : ℕ) := by
    apply (le_div_iff₀ hden).2
    have hhalf : (1 : ℝ) / 2 * ((2 * r : ℕ) : ℝ) = r := by
      rw [Nat.cast_mul]
      ring
    rw [hhalf]
    exact hsum
  unfold averageSensitivity
  refine le_iSup_of_le σ ?_
  refine le_iSup_of_le ⟨d, hoptPos⟩ ?_
  rw [extendedRatio_of_pos_denominator hoptPos, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [hopt]
  norm_num [Nat.cast_mul] at havg ⊢
  linarith

end DeterministicSensitivity

namespace AAAI

/-- Paper-facing form of `prop:det-worst-case-sensitivity-lower`. -/
theorem deterministicWorstCaseSensitivityLowerBound
    (n : ℕ) (hn : 2 ≤ n) (F : RuleFamily Bool)
    (hdet : DeterministicSensitivity.IsDeterministic F)
    (hfinite : DeterministicSensitivity.HasFiniteDistortion F) :
    1 ≤ DeterministicSensitivity.worstCaseSensitivity F n hn :=
  DeterministicSensitivity.deterministic_worstCase_lower n hn F hdet hfinite

/-- Paper-facing form of `prop:det-majority-sensitivity-lower`. -/
theorem deterministicStrictMajoritySensitivityLowerBound
    (r : ℕ) (hr : 1 ≤ r) (F : RuleFamily Bool)
    (hdet : DeterministicSensitivity.IsDeterministic F)
    (hfinite : DeterministicSensitivity.HasFiniteDistortion F)
    (hmajority : DeterministicSensitivity.SelectsStrictMajority F) :
    1 ≤ DeterministicSensitivity.averageSensitivity F (2 * r) (by omega) :=
  DeterministicSensitivity.deterministic_strictMajority_average_lower
    r hr F hdet hfinite hmajority

end AAAI

end

end MetricVoting


