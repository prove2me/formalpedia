-- Prove2me | Definitions.hex_52.hex_cd.Def_MetricVoting_Upstream_FiniteGame
-- name    : MetricVoting_Upstream_FiniteGame
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:28:42.827057+00:00
-- url     : https://prove2.me/theorems/52cdef8a-135e-5a59-8a01-e74922169524
-- title:
--   Finite Condorcet games used by the bounded-randomness theorem
-- statement:
--   This file formalizes the finite game-theoretic interface of Cai et al.
--   (arXiv:2602.08871v1, Sections 2--3).  The diagonal convention is part of
--   the definition: `s(a,a)=1/2`.  Consequently the Condorcet payoff is a
--   constant-sum game, a fact proved below directly from the finite profile.

import Definitions.hex_18.hex_62.Def_MetricVoting_SocialChoice_Basic
import Definitions.hex_b4.hex_0f.Def_MetricVoting_Stability

/-!
# Finite Condorcet games used by the bounded-randomness theorem

This file formalizes the finite game-theoretic interface of Cai et al.
(arXiv:2602.08871v1, Sections 2--3).  The diagonal convention is part of
the definition: `s(a,a)=1/2`.  Consequently the Condorcet payoff is a
constant-sum game, a fact proved below directly from the finite profile.

No equilibrium-existence result is assumed or declared here.  A maximal
lottery is represented by its defining maximin inequality; later upstream
modules can construct such an object by a certified finite minimax proof.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- Indicator for one voter's strict comparison. -/
def pairwiseVote {V : Type u} {C : Type v}
    (sigma : Profile V C) (voter : V) (a b : C) : Real := by
  classical
  exact if Profile.RanksAbove sigma voter a b then 1 else 0

/-- The pairwise fraction `s_{a \succ b}`, with the paper's convention
`s_{a \succ a}=1/2`. -/
def pairwiseFraction {V : Type u} {C : Type v} [Fintype V]
    (sigma : Profile V C) (a b : C) : Real :=
  by
    classical
    exact if a = b then 1 / 2
      else finiteAverage fun voter => pairwiseVote sigma voter a b

@[simp]
theorem pairwiseFraction_self {V : Type u} {C : Type v} [Fintype V]
    (sigma : Profile V C) (a : C) :
    pairwiseFraction sigma a a = 1 / 2 := by
  simp [pairwiseFraction]

theorem pairwiseFraction_nonneg {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] (sigma : Profile V C) (a b : C) :
    0 <= pairwiseFraction sigma a b := by
  by_cases hab : a = b
  · subst b
    rw [pairwiseFraction_self]
    norm_num
  · rw [pairwiseFraction, if_neg hab]
    exact (finiteAverage_mem_Icc _ Fintype.card_pos (fun voter => by
      by_cases h : Profile.RanksAbove sigma voter a b <;>
        simp [pairwiseVote, h])).1

theorem pairwiseFraction_le_one {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] (sigma : Profile V C) (a b : C) :
    pairwiseFraction sigma a b <= 1 := by
  by_cases hab : a = b
  · subst b
    rw [pairwiseFraction_self]
    norm_num
  · rw [pairwiseFraction, if_neg hab]
    exact (finiteAverage_mem_Icc _ Fintype.card_pos (fun voter => by
      by_cases h : Profile.RanksAbove sigma voter a b <;>
        simp [pairwiseVote, h])).2

private theorem voter_pairwise_complement {V : Type u} {C : Type v}
    (sigma : Profile V C) (voter : V) (a b : C) (hab : a ≠ b) :
    pairwiseVote sigma voter a b + pairwiseVote sigma voter b a = 1 := by
  classical
  letI : LinearOrder C := sigma voter
  have hlt : a < b ∨ b < a := lt_or_gt_of_ne hab
  rcases hlt with h | h
  · have habove : Profile.RanksAbove sigma voter a b := h
    have hnabove : ¬Profile.RanksAbove sigma voter b a := LT.lt.asymm h
    simp [pairwiseVote, habove, hnabove]
  · have habove : Profile.RanksAbove sigma voter b a := h
    have hnabove : ¬Profile.RanksAbove sigma voter a b := LT.lt.asymm h
    simp [pairwiseVote, habove, hnabove]

/-- The finite tournament is constant-sum, including on the diagonal. -/
theorem pairwiseFraction_add_reverse {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] (sigma : Profile V C) (a b : C) :
    pairwiseFraction sigma a b + pairwiseFraction sigma b a = 1 := by
  by_cases hab : a = b
  · subst b
    rw [pairwiseFraction_self]
    norm_num
  · have hba : b ≠ a := fun h => hab h.symm
    rw [pairwiseFraction, pairwiseFraction, if_neg hab, if_neg hba]
    unfold finiteAverage
    rw [← add_div, ← Finset.sum_add_distrib]
    simp_rw [voter_pairwise_complement sigma _ a b hab]
    simp [Fintype.card_ne_zero]

/-- Expected Condorcet payoff `s_{P \succ Q}` of two finite lotteries. -/
def condorcetPayoff {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p q : Lottery C) : Real :=
  ∑ a : C, Lottery.realMass p a *
    ∑ b : C, Lottery.realMass q b * pairwiseFraction sigma a b

/-- Payoff of a pure candidate against a lottery. -/
def candidateAgainstLottery {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (a : C) (q : Lottery C) : Real :=
  ∑ b : C, Lottery.realMass q b * pairwiseFraction sigma a b

@[simp]
theorem condorcetPayoff_pure_left {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [DecidableEq C]
    (sigma : Profile V C) (a : C) (q : Lottery C) :
    condorcetPayoff sigma (PMF.pure a) q = candidateAgainstLottery sigma a q := by
  classical
  unfold condorcetPayoff candidateAgainstLottery
  rw [Finset.sum_eq_single a]
  · simp [Lottery.realMass]
  · intro b _ hba
    simp [Lottery.realMass, PMF.pure_apply, hba]
  · simp

@[simp]
theorem condorcetPayoff_pure_right {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [DecidableEq C]
    (sigma : Profile V C) (p : Lottery C) (b : C) :
    condorcetPayoff sigma p (PMF.pure b) =
      ∑ a : C, Lottery.realMass p a * pairwiseFraction sigma a b := by
  classical
  unfold condorcetPayoff
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [Finset.sum_eq_single b]
  · simp [Lottery.realMass]
  · intro c _ hcb
    simp [Lottery.realMass, PMF.pure_apply, hcb]
  · simp

/-- Constant-sum identity for mixed strategies. -/
theorem condorcetPayoff_add_reverse {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p q : Lottery C) :
    condorcetPayoff sigma p q + condorcetPayoff sigma q p = 1 := by
  classical
  unfold condorcetPayoff
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑ a : C, ∑ b : C,
          Lottery.realMass q a *
            (Lottery.realMass p b * pairwiseFraction sigma a b)) =
        ∑ a : C, ∑ b : C,
          Lottery.realMass q b *
            (Lottery.realMass p a * pairwiseFraction sigma b a) := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  calc
    ∑ a : C,
        ((∑ b : C, Lottery.realMass p a *
            (Lottery.realMass q b * pairwiseFraction sigma a b)) +
          ∑ b : C, Lottery.realMass q b *
            (Lottery.realMass p a * pairwiseFraction sigma b a)) =
        ∑ a : C, ∑ b : C,
          Lottery.realMass p a * Lottery.realMass q b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      calc
        Lottery.realMass p a *
              (Lottery.realMass q b * pairwiseFraction sigma a b) +
            Lottery.realMass q b *
              (Lottery.realMass p a * pairwiseFraction sigma b a) =
            Lottery.realMass p a * Lottery.realMass q b *
              (pairwiseFraction sigma a b + pairwiseFraction sigma b a) := by ring
        _ = Lottery.realMass p a * Lottery.realMass q b := by
          rw [pairwiseFraction_add_reverse]
          ring
    _ = ∑ a : C, Lottery.realMass p a *
          (∑ b : C, Lottery.realMass q b) := by
      simp_rw [Finset.mul_sum]
    _ = 1 := by
      rw [Lottery.sum_realMass_eq_one]
      simpa using Lottery.sum_realMass_eq_one p

/-- A maximal lottery, stated by the exact maximin inequality used in the
upstream proof. -/
def IsMaximalLottery {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (p : Lottery C) : Prop :=
  ∀ q : Lottery C, 1 / 2 <= condorcetPayoff sigma p q

/-- Cai et al.'s representative approximate maximal lottery. -/
def IsRepresentativeApproxMaximal {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (epsilon : Real) (p : Lottery C) : Prop :=
  ∃ pMax : Lottery C,
    IsMaximalLottery sigma pMax ∧
      p.support ⊆ pMax.support ∧
      ∀ a : C, candidateAgainstLottery sigma a p <= 1 / 2 + epsilon

/-- An exact maximal lottery is a zero-error representative approximate
maximal lottery. -/
theorem maximal_isRepresentativeApproxMaximal_zero
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [DecidableEq C]
    (sigma : Profile V C) (p : Lottery C) (hp : IsMaximalLottery sigma p) :
    IsRepresentativeApproxMaximal sigma 0 p := by
  refine ⟨p, hp, Set.Subset.rfl, ?_⟩
  intro a
  have hmax := hp (PMF.pure a)
  have hsum := condorcetPayoff_add_reverse sigma p (PMF.pure a)
  rw [condorcetPayoff_pure_left] at hsum
  linarith

end

end MetricVoting.Upstream


