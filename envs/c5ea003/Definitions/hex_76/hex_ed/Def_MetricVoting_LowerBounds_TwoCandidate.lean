-- Prove2me | Definitions.hex_76.hex_ed.Def_MetricVoting_LowerBounds_TwoCandidate
-- name    : MetricVoting_LowerBounds_TwoCandidate
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:03:00.850986+00:00
-- url     : https://prove2.me/theorems/76ed201a-5fc1-5e10-b0ea-c2436cb4f8fc
-- title:
--   Two-candidate lower bounds
-- statement:
--   This file formalizes the co-location argument behind
--   `lem:finite-distortion-unanimity` and the replacement-chain argument behind
--   `prop:deterministic-privacy-lower`.

import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Definitions.hex_e0.hex_22.Def_MetricVoting_SocialChoice

/-!
# Two-candidate lower bounds

This file formalizes the co-location argument behind
`lem:finite-distortion-unanimity` and the replacement-chain argument behind
`prop:deterministic-privacy-lower`.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal

noncomputable section

universe u v

namespace TwoCandidate

variable {V : Type u} {C : Type v}

/-- The coordinate used by the co-location pseudometric: all voters and `a`
are placed at `0`, while every other candidate is placed at `1`. -/
def colocCoordinate (a : C) (x : V ⊕ C) : ℝ := by
  classical
  exact match x with
    | Sum.inl _ => 0
    | Sum.inr c => if c = a then 0 else 1

/-- The pseudometric pulled back from the real line along `colocCoordinate`. -/
@[reducible]
def colocPseudoMetricSpace (a : C) : PseudoMetricSpace (V ⊕ C) :=
  PseudoMetricSpace.induced (colocCoordinate (V := V) a) inferInstance

@[simp]
theorem coloc_voter_candidate_a (a : C) (v : V) :
    pseudoDistance (colocPseudoMetricSpace (V := V) a) (Sum.inl v) (Sum.inr a) = 0 := by
  classical
  unfold pseudoDistance colocPseudoMetricSpace
  change dist (colocCoordinate (V := V) a (Sum.inl v))
    (colocCoordinate (V := V) a (Sum.inr a)) = 0
  simp [colocCoordinate]

@[simp]
theorem coloc_voter_candidate_ne (a c : C) (v : V) (hca : c ≠ a) :
    pseudoDistance (colocPseudoMetricSpace (V := V) a) (Sum.inl v) (Sum.inr c) = 1 := by
  classical
  unfold pseudoDistance colocPseudoMetricSpace
  change dist (colocCoordinate (V := V) a (Sum.inl v))
    (colocCoordinate (V := V) a (Sum.inr c)) = 1
  simp [colocCoordinate, hca]

/-- On a two-candidate unanimous profile, the co-location pseudometric is
ordinally consistent. -/
theorem coloc_consistent
    [Fintype C] [Nonempty C]
    (a b : C) (hab : a ≠ b) (htwo : ∀ c : C, c = a ∨ c = b)
    (σ : Profile V C) (hunanimous : ∀ v : V, σ.RanksAbove v a b) :
    PseudoMetricConsistent σ (colocPseudoMetricSpace (V := V) a) := by
  intro v x y hxy
  rcases htwo x with hx | hx
  · subst x
    rcases htwo y with hy | hy
    · subst y
      exact (Preference.ranksAbove_irrefl (σ v) a hxy).elim
    · subst y
      rw [coloc_voter_candidate_a, coloc_voter_candidate_ne a b v (Ne.symm hab)]
      norm_num
  · subst x
    rcases htwo y with hy | hy
    · subst y
      exact (Preference.ranksAbove_asymm (σ v) (hunanimous v) hxy).elim
    · subst y
      exact (Preference.ranksAbove_irrefl (σ v) b hxy).elim

/-- The bundled consistent co-location pseudometric. -/
def colocMetric
    [Fintype C] [Nonempty C]
    (a b : C) (hab : a ≠ b) (htwo : ∀ c : C, c = a ∨ c = b)
    (σ : Profile V C) (hunanimous : ∀ v : V, σ.RanksAbove v a b) :
    ConsistentPseudoMetric σ where
  space := colocPseudoMetricSpace (V := V) a
  consistent := coloc_consistent a b hab htwo σ hunanimous

@[simp]
theorem coloc_candidateSocialCost_a
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (a b : C) (hab : a ≠ b) (htwo : ∀ c : C, c = a ∨ c = b)
    (σ : Profile V C) (hunanimous : ∀ v : V, σ.RanksAbove v a b) :
    candidateSocialCost (colocMetric a b hab htwo σ hunanimous) a = 0 := by
  simp [candidateSocialCost, ConsistentPseudoMetric.voterCandidateDistance,
    ConsistentPseudoMetric.distance, colocMetric, coloc_voter_candidate_a]

@[simp]
theorem coloc_candidateSocialCost_b
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (a b : C) (hab : a ≠ b) (htwo : ∀ c : C, c = a ∨ c = b)
    (σ : Profile V C) (hunanimous : ∀ v : V, σ.RanksAbove v a b) :
    candidateSocialCost (colocMetric a b hab htwo σ hunanimous) b = 1 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  simp [candidateSocialCost, ConsistentPseudoMetric.voterCandidateDistance,
    ConsistentPseudoMetric.distance, colocMetric, coloc_voter_candidate_ne, Ne.symm hab, hcard]

theorem coloc_optimalSocialCost_zero
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (a b : C) (hab : a ≠ b) (htwo : ∀ c : C, c = a ∨ c = b)
    (σ : Profile V C) (hunanimous : ∀ v : V, σ.RanksAbove v a b) :
    optimalSocialCost (colocMetric a b hab htwo σ hunanimous) = 0 := by
  apply le_antisymm
  · simpa using optimalSocialCost_le (colocMetric a b hab htwo σ hunanimous) a
  · exact optimalSocialCost_nonneg _

/-- In the co-location metric, lottery cost is exactly the mass assigned to
the non-unanimous candidate. -/
theorem coloc_lotterySocialCost
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (a b : C) (hab : a ≠ b) (htwo : ∀ c : C, c = a ∨ c = b)
    (σ : Profile V C) (hunanimous : ∀ v : V, σ.RanksAbove v a b)
    (p : Lottery C) :
    lotterySocialCost (colocMetric a b hab htwo σ hunanimous) p =
      Lottery.realMass p b := by
  classical
  have huniv : (Finset.univ : Finset C) = {a, b} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    simpa [eq_comm] using htwo c
  rw [lotterySocialCost, Lottery.expectation, huniv]
  simp [hab, coloc_candidateSocialCost_a, coloc_candidateSocialCost_b]

/-- A PMF on a two-element type whose mass at `b` is zero is the point mass
at the other candidate `a`. -/
theorem lottery_eq_pure_of_two_of_realMass_eq_zero
    [Fintype C] (a b : C) (hab : a ≠ b)
    (htwo : ∀ c : C, c = a ∨ c = b) (p : Lottery C)
    (hb : Lottery.realMass p b = 0) : p = PMF.pure a := by
  classical
  have hpb : p b = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff (p b)).mp hb with hzero | htop
    · exact hzero
    · exact (p.apply_ne_top b htop).elim
  have huniv : (Finset.univ : Finset C) = {a, b} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    simpa [eq_comm] using htwo c
  have hpa : p a = 1 := by
    have hsum : ∑ c : C, p c = 1 := by
      simpa only [tsum_fintype] using p.tsum_coe
    rw [huniv] at hsum
    simpa [hab, hpb] using hsum
  apply PMF.ext
  intro c
  rcases htwo c with rfl | rfl
  · simp [PMF.pure_apply, hpa]
  · simp [PMF.pure_apply, Ne.symm hab, hpb]

/-- `PMF.pure` is injective.  This small bridge is kept local because mathlib's
PMF API exposes the application formula rather than a named injectivity lemma. -/
theorem pure_injective {α : Type*} {a b : α}
    (h : PMF.pure a = PMF.pure b) : a = b := by
  classical
  by_contra hab
  have happ := congrArg (fun p : PMF α ↦ p a) h
  simp [PMF.pure_apply, hab] at happ

/-- `lem:finite-distortion-unanimity`: finite distortion forces unanimity on
every genuinely two-candidate type. -/
theorem unanimity_from_finite_distortion
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : VotingRule V C) (hfinite : ruleDistortion F ≠ ⊤)
    (a b : C) (hab : a ≠ b) (htwo : ∀ c : C, c = a ∨ c = b)
    (σ : Profile V C) (hunanimous : ∀ v : V, σ.RanksAbove v a b) :
    F σ = PMF.pure a := by
  let d := colocMetric a b hab htwo σ hunanimous
  have hzero : optimalSocialCost d = 0 := coloc_optimalSocialCost_zero _ _ _ _ _ _
  have hcost : lotterySocialCost d (F σ) = 0 :=
    finiteDistortion_zero_cost_of_zero_optimum F hfinite σ d hzero
  apply lottery_eq_pure_of_two_of_realMass_eq_zero a b hab htwo
  rw [← coloc_lotterySocialCost a b hab htwo σ hunanimous]
  exact hcost

/-! ## The canonical Bool chain for deterministic privacy -/

/-- The reverse of Bool's standard linear order. -/
@[reducible]
def reverseBoolOrder : LinearOrder Bool :=
  (inferInstance : LinearOrder (OrderDual Bool))

/-- At threshold `t`, voters with index below `t` rank `true` above `false`,
and all remaining voters rank `false` above `true`. -/
@[reducible]
def chainProfile (n : ℕ) (t : Fin (n + 1)) : Profile (Fin n) Bool :=
  fun i ↦ if i.val < t.val then reverseBoolOrder else inferInstance

theorem chainProfile_zero_unanimous (n : ℕ) (v : Fin n) :
    (chainProfile n 0).RanksAbove v false true := by
  change Preference.ranksAbove
    (if v.val < (0 : Fin (n + 1)).val then reverseBoolOrder else inferInstance)
    false true
  rw [if_neg (by simp)]
  rfl

theorem chainProfile_last_unanimous (n : ℕ) (v : Fin n) :
    (chainProfile n (Fin.last n)).RanksAbove v true false := by
  have hv : v.val < (Fin.last n).val := by simp
  change Preference.ranksAbove
    (if v.val < (Fin.last n).val then reverseBoolOrder else inferInstance)
    true false
  rw [if_pos hv]
  rfl

theorem standard_ne_reverseBoolOrder :
    (inferInstance : LinearOrder Bool) ≠ reverseBoolOrder := by
  intro h
  have hfalseTrue : @LT.lt Bool (inferInstance : LinearOrder Bool).toLT false true := by
    decide
  rw [h] at hfalseTrue
  exact (show ¬(@LT.lt Bool reverseBoolOrder.toLT false true) by decide) hfalseTrue

theorem chainProfile_adjacent (n : ℕ) (t : Fin n) :
    (chainProfile n t.castSucc).ReplacementAdjacent (chainProfile n t.succ) := by
  refine ⟨t, ?_, ?_⟩
  · simp [chainProfile, standard_ne_reverseBoolOrder]
  · intro u hut
    have huv : u.val ≠ t.val := fun h ↦ hut (Fin.ext h)
    have hlt : (u.val < t.val) ↔ (u.val < t.val + 1) := by omega
    change (if u.val < t.val then reverseBoolOrder else inferInstance) =
      (if u.val < t.val + 1 then reverseBoolOrder else inferInstance)
    exact if_congr hlt rfl rfl

/-- A finite chain with unequal endpoints changes on at least one adjacent
pair. -/
theorem exists_adjacent_ne_of_endpoints_ne
    {α : Type*} {n : ℕ} (f : Fin (n + 1) → α)
    (hend : f 0 ≠ f (Fin.last n)) :
    ∃ t : Fin n, f t.castSucc ≠ f t.succ := by
  by_contra h
  push Not at h
  have hconst : ∀ i : Fin (n + 1), f i = f 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih => exact (h j).symm.trans ih
  exact hend ((hconst 0).trans (hconst (Fin.last n)).symm)

/-- The deterministic rule represented by its selected candidate. -/
def deterministicRule {V : Type*} {C : Type*}
    (winner : Profile V C → C) : VotingRule V C :=
  fun σ ↦ PMF.pure (winner σ)

/-- P112: when a deterministic selection changes, the singleton event of
the old winner has probabilities exactly one and zero on the two profiles. -/
theorem deterministic_change_event_probabilities
    {V : Type*} {C : Type*} [Fintype C]
    (winner : Profile V C → C) {σ τ : Profile V C}
    (hchange : winner σ ≠ winner τ) :
    releasedWinnerProbability
        (deterministicRule winner σ) ({winner σ} : Set C) = 1 ∧
      releasedWinnerProbability
        (deterministicRule winner τ) ({winner σ} : Set C) = 0 := by
  classical
  constructor
  · rw [releasedWinnerProbability, Lottery.eventProbability_eq_toOuterMeasure]
    simp [deterministicRule]
  · rw [releasedWinnerProbability, Lottery.eventProbability_eq_toOuterMeasure]
    simp [deterministicRule, hchange]

/-- The point probabilities witnessing failure of nontrivial approximate DP
when a deterministic selection changes across one replacement edge. -/
theorem deterministic_change_forces_delta_one
    {V : Type*} {C : Type*} [Fintype C]
    (winner : Profile V C → C) (ε δ : ℝ)
    (hDP : ApproxDifferentiallyPrivate (deterministicRule winner) ε δ)
    {σ τ : Profile V C} (hadj : σ.ReplacementAdjacent τ)
    (hchange : winner σ ≠ winner τ) :
    1 ≤ δ := by
  classical
  have hineq := hDP.2.2 σ τ hadj ({winner σ} : Set C)
  obtain ⟨hsigma, htau⟩ := deterministic_change_event_probabilities winner hchange
  rw [hsigma, htau, mul_zero, zero_add] at hineq
  exact hineq

end TwoCandidate

namespace AAAI

/-- Paper-facing form of `lem:finite-distortion-unanimity`. -/
theorem twoCandidateUnanimityFromFiniteDistortion
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : VotingRule V C) (hfinite : ruleDistortion F ≠ ⊤)
    (a b : C) (hab : a ≠ b) (htwo : ∀ c : C, c = a ∨ c = b)
    (σ : Profile V C) (hunanimous : ∀ v : V, σ.RanksAbove v a b) :
    F σ = PMF.pure a :=
  TwoCandidate.unanimity_from_finite_distortion F hfinite a b hab htwo σ hunanimous

/-- Paper-facing form of `prop:deterministic-privacy-lower` on the canonical
two-candidate type `Bool` and the canonical `Fin n` voter type. -/
theorem deterministicPrivacyLowerBound
    (n : ℕ) [Nonempty (Fin n)]
    (winner : Profile (Fin n) Bool → Bool)
    (hfinite : ruleDistortion (TwoCandidate.deterministicRule winner) ≠ ⊤)
    (ε δ : ℝ)
    (hDP : ApproxDifferentiallyPrivate
      (TwoCandidate.deterministicRule winner) ε δ) :
    1 ≤ δ := by
  let f : Fin (n + 1) → Bool := fun t ↦ winner (TwoCandidate.chainProfile n t)
  have hfalse : f 0 = false := by
    have hout := twoCandidateUnanimityFromFiniteDistortion
      (TwoCandidate.deterministicRule winner) hfinite false true (by decide)
      (fun c ↦ by cases c <;> simp) (TwoCandidate.chainProfile n 0)
      (TwoCandidate.chainProfile_zero_unanimous n)
    exact TwoCandidate.pure_injective hout
  have htrue : f (Fin.last n) = true := by
    have hout := twoCandidateUnanimityFromFiniteDistortion
      (TwoCandidate.deterministicRule winner) hfinite true false (by decide)
      (fun c ↦ by cases c <;> simp) (TwoCandidate.chainProfile n (Fin.last n))
      (TwoCandidate.chainProfile_last_unanimous n)
    exact TwoCandidate.pure_injective hout
  have hend : f 0 ≠ f (Fin.last n) := by simp [hfalse, htrue]
  obtain ⟨t, ht⟩ := TwoCandidate.exists_adjacent_ne_of_endpoints_ne f hend
  exact TwoCandidate.deterministic_change_forces_delta_one winner ε δ hDP
    (TwoCandidate.chainProfile_adjacent n t) ht

end AAAI

end

end MetricVoting


