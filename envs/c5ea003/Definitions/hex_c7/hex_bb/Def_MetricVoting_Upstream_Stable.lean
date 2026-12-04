-- Prove2me | Definitions.hex_c7.hex_bb.Def_MetricVoting_Upstream_Stable
-- name    : MetricVoting_Upstream_Stable
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:41:11.725073+00:00
-- url     : https://prove2.me/theorems/c7bb5e6e-ced2-5799-ba8b-476c85a5fcfa
-- title:
--   Stable lotteries and their representative inequality
-- statement:
--   All probabilities are finite sums.  A pure candidate is compared with a
--   `k`-list using the tie-breaking convention of Cai et al.: if the candidate is
--   best in the combined multiset, its share is one over one plus its multiplicity
--   in the opposing list; otherwise its share is zero.

import Definitions.hex_ff.hex_dc.Def_MetricVoting_Upstream_EmpiricalThreshold

/-!
# Stable lotteries and their representative inequality

All probabilities are finite sums.  A pure candidate is compared with a
`k`-list using the tie-breaking convention of Cai et al.: if the candidate is
best in the combined multiset, its share is one over one plus its multiplicity
in the opposing list; otherwise its share is zero.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- The tie-broken share of candidate `a` against one ordered `k`-list, from
one voter's point of view. -/
def candidateBeatsListAtVoter {V : Type u} {C : Type v} {k : Nat}
    (sigma : Profile V C) (voter : V) (a : C) (S : KList k C) : Real := by
  classical
  exact if ∀ i : Fin k,
      S i = a ∨ Profile.RanksAbove sigma voter a (S i) then
    1 / ((Finset.univ.filter fun i : Fin k => S i = a).card + 1 : Nat)
  else 0

theorem candidateBeatsListAtVoter_nonneg
    {V : Type u} {C : Type v} {k : Nat}
    (sigma : Profile V C) (voter : V) (a : C) (S : KList k C) :
    0 ≤ candidateBeatsListAtVoter sigma voter a S := by
  classical
  unfold candidateBeatsListAtVoter
  split_ifs <;> positivity

theorem candidateBeatsListAtVoter_le_one
    {V : Type u} {C : Type v} {k : Nat}
    (sigma : Profile V C) (voter : V) (a : C) (S : KList k C) :
    candidateBeatsListAtVoter sigma voter a S ≤ 1 := by
  classical
  unfold candidateBeatsListAtVoter
  split_ifs
  · apply (div_le_one (by positivity)).2
    exact_mod_cast Nat.le_add_left 1
      (Finset.univ.filter fun i : Fin k => S i = a).card
  · norm_num

/-- Attack probability of a pure candidate against `k` independent draws
from a lottery, for one voter. -/
def stableAttackAtVoter {V : Type u} {C : Type v}
    [Fintype C] (sigma : Profile V C) (k : Nat)
    (voter : V) (a : C) (p : Lottery C) : Real :=
  sampleExpectation (q := k) p
    (fun S : KList k C => candidateBeatsListAtVoter sigma voter a S)

/-- Voter-average attack probability of a pure candidate. -/
def stableAttack {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (k : Nat)
    (a : C) (p : Lottery C) : Real :=
  finiteAverage fun voter => stableAttackAtVoter sigma k voter a p

theorem stableAttackAtVoter_nonneg
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C) (p : Lottery C) :
    0 ≤ stableAttackAtVoter sigma k voter a p := by
  unfold stableAttackAtVoter
  exact sampleExpectation_nonneg p fun S =>
    candidateBeatsListAtVoter_nonneg sigma voter a S

theorem stableAttackAtVoter_le_one
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C) (p : Lottery C) :
    stableAttackAtVoter sigma k voter a p ≤ 1 := by
  unfold stableAttackAtVoter
  calc
    sampleExpectation p
          (fun S : KList k C => candidateBeatsListAtVoter sigma voter a S) ≤
        sampleExpectation p (fun _ : KList k C => 1) :=
      sampleExpectation_mono p fun S =>
        candidateBeatsListAtVoter_le_one sigma voter a S
    _ = 1 := sampleExpectation_const p 1

/-- Exact stable `k`-lottery inequality in the form consumed downstream. -/
def IsStableLottery {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (k : Nat) (p : Lottery C) : Prop :=
  ∀ a : C, stableAttack sigma k a p ≤ 1 / (k + 1 : Nat)

/-- Representative approximate Stable lottery, including containment in the
support of an exact Stable lottery. -/
def IsRepresentativeApproxStable {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (k : Nat) (epsilon : Real) (p : Lottery C) : Prop :=
  ∃ pStable : Lottery C,
    IsStableLottery sigma k pStable ∧
      p.support ⊆ pStable.support ∧
      ∀ a : C, stableAttack sigma k a p ≤ 1 / (k + 1 : Nat) + epsilon

/-- Mass assigned by a lottery to a finite candidate set. -/
def finsetMass {C : Type v} (p : Lottery C) (J : Finset C) : Real :=
  ∑ c ∈ J, Lottery.realMass p c

theorem finsetMass_nonneg {C : Type v} (p : Lottery C) (J : Finset C) :
    0 ≤ finsetMass p J := by
  exact Finset.sum_nonneg fun c _ => Lottery.realMass_nonneg p c

/-- Indicator that every entry of an ordered list lies in a finite set. -/
def allInFinsetIndicator {C : Type v} {k : Nat}
    (J : Finset C) (S : KList k C) : Real := by
  classical
  exact if ∀ i : Fin k, S i ∈ J then 1 else 0

/-- The probability that all `k` independent samples belong to `J` is the
`k`th power of the mass of `J`. -/
theorem sampleExpectation_all_mem_finset
    {C : Type v} [Fintype C] (p : Lottery C) (J : Finset C) (k : Nat) :
    sampleExpectation (q := k) p (allInFinsetIndicator (k := k) J) =
      (finsetMass p J) ^ k := by
  classical
  unfold sampleExpectation sampleWeight finsetMass allInFinsetIndicator
  have hfin : Fintype.piFinset (fun _ : Fin k => J) =
      Finset.univ.filter (fun S : KList k C => ∀ i : Fin k, S i ∈ J) := by
    ext S
    simp [Fintype.mem_piFinset]
  rw [show
      (∑ S : KList k C,
          (∏ i : Fin k, Lottery.realMass p (S i)) *
            (if ∀ i : Fin k, S i ∈ J then 1 else 0)) =
        ∑ S ∈ Fintype.piFinset (fun _ : Fin k => J),
          ∏ i : Fin k, Lottery.realMass p (S i) by
    rw [hfin]
    simpa [mul_ite] using
      (Finset.sum_filter
        (s := (Finset.univ : Finset (KList k C)))
        (fun S : KList k C => ∀ i : Fin k, S i ∈ J)
        (fun S : KList k C => ∏ i : Fin k, Lottery.realMass p (S i))).symm]
  rw [Finset.sum_prod_piFinset]
  simp [Finset.prod_const, Fintype.card_fin]

/-- Fraction of voters who rank `a` above every member of `J`. -/
def setDominanceFraction {V : Type u} {C : Type v} [Fintype V]
    (sigma : Profile V C) (a : C) (J : Finset C) : Real :=
  by
    classical
    exact finiteAverage fun voter =>
      if ∀ j ∈ J, Profile.RanksAbove sigma voter a j then 1 else 0

theorem candidateBeatsListAtVoter_eq_one_of_range_subset
    {V : Type u} {C : Type v} {k : Nat}
    (sigma : Profile V C) (voter : V) (a : C) (J : Finset C)
    (haJ : a ∉ J) (S : KList k C)
    (hS : ∀ i : Fin k, S i ∈ J)
    (hdom : ∀ j ∈ J, Profile.RanksAbove sigma voter a j) :
    candidateBeatsListAtVoter sigma voter a S = 1 := by
  classical
  have hbest : ∀ i : Fin k,
      S i = a ∨ Profile.RanksAbove sigma voter a (S i) := by
    intro i
    exact Or.inr (hdom (S i) (hS i))
  have hcount : (Finset.univ.filter fun i : Fin k => S i = a).card = 0 := by
    have hne : ∀ i : Fin k, S i ≠ a := by
      intro i hia
      exact haJ (hia ▸ hS i)
    simp [hne]
  simp [candidateBeatsListAtVoter, hbest, hcount]

/-- A voter who ranks `a` above `J` contributes at least `p(J)^k` to the
attack probability, by restricting to the event that every draw lies in `J`. -/
theorem pow_finsetMass_le_stableAttackAtVoter
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C)
    (J : Finset C) (haJ : a ∉ J) (p : Lottery C)
    (hdom : ∀ j ∈ J, Profile.RanksAbove sigma voter a j) :
    (finsetMass p J) ^ k ≤ stableAttackAtVoter sigma k voter a p := by
  classical
  rw [← sampleExpectation_all_mem_finset p J k]
  unfold stableAttackAtVoter allInFinsetIndicator
  apply sampleExpectation_mono
  intro S
  by_cases hS : ∀ i : Fin k, S i ∈ J
  · rw [if_pos hS,
      candidateBeatsListAtVoter_eq_one_of_range_subset
        sigma voter a J haJ S hS hdom]
  · rw [if_neg hS]
    exact candidateBeatsListAtVoter_nonneg sigma voter a S

/-- Finite-sum form of the representative-stability lower bound. -/
theorem setDominance_mul_pow_mass_le_stableAttack
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (a : C)
    (J : Finset C) (haJ : a ∉ J) (p : Lottery C) :
    setDominanceFraction sigma a J * (finsetMass p J) ^ k ≤
      stableAttack sigma k a p := by
  classical
  have hcard : (0 : Real) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  unfold setDominanceFraction stableAttack finiteAverage
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hcard).2
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro voter _
  by_cases hdom : ∀ j ∈ J, Profile.RanksAbove sigma voter a j
  · rw [if_pos hdom, one_mul]
    exact pow_finsetMass_le_stableAttackAtVoter
      sigma k voter a J haJ p hdom
  · rw [if_neg hdom, zero_mul]
    exact stableAttackAtVoter_nonneg sigma k voter a p

/-- `lem:stability_representative`, in a division-free form that remains valid
when `p(J)=0` as well. -/
theorem stability_representative_mul
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (epsilon : Real)
    (p : Lottery C) (hp : IsRepresentativeApproxStable sigma k epsilon p)
    (a : C) (J : Finset C) (haJ : a ∉ J) :
    setDominanceFraction sigma a J * (finsetMass p J) ^ k ≤
      1 / (k + 1 : Nat) + epsilon := by
  obtain ⟨_pStable, _hexact, _hsupport, happ⟩ := hp
  exact (setDominance_mul_pow_mass_le_stableAttack
    sigma k a J haJ p).trans (happ a)

/-- Inverse-power form stated in the source. -/
theorem stability_representative
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (epsilon : Real)
    (p : Lottery C) (hp : IsRepresentativeApproxStable sigma k epsilon p)
    (a : C) (J : Finset C) (haJ : a ∉ J)
    (hJ : 0 < finsetMass p J) :
    setDominanceFraction sigma a J ≤
      (1 / (k + 1 : Nat) + epsilon) * (finsetMass p J) ^ (-(k : Int)) := by
  have hpow : 0 < (finsetMass p J) ^ k := pow_pos hJ k
  have hmul := stability_representative_mul sigma k epsilon p hp a J haJ
  rw [zpow_neg, zpow_natCast]
  calc
    setDominanceFraction sigma a J ≤
        (1 / (k + 1 : Nat) + epsilon) / (finsetMass p J) ^ k :=
      (le_div_iff₀ hpow).2 (by simpa [mul_comm] using hmul)
    _ = (1 / (k + 1 : Nat) + epsilon) *
        ((finsetMass p J) ^ k)⁻¹ := by rw [div_eq_mul_inv]

end

end MetricVoting.Upstream


