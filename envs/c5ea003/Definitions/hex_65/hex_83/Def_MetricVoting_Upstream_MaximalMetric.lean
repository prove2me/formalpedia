-- Prove2me | Definitions.hex_65.hex_83.Def_MetricVoting_Upstream_MaximalMetric
-- name    : MetricVoting_Upstream_MaximalMetric
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:48:16.941477+00:00
-- url     : https://prove2.me/theorems/65834084-87c0-5bb4-aa9a-ce25182f9409
-- title:
--   Metric bounds for representative approximate Maximal lotteries
-- statement:
--   This file proves the Maximal-lottery component bounds used in the bounded
--   randomness construction.  The proof is a finite-sum version of Cai et al.,
--   Sections 5 and 7.  We use the rational two-hop choice `theta = 1/4`; this gives
--   the slightly weaker support bound `9` in place of `4 + sqrt 17`, but it is
--   still exactly strong enough for the published `3 + 28 epsilon` estimate.

import Definitions.hex_ec.hex_00.Def_MetricVoting_Upstream_PrunedStable
import Definitions.hex_b4.hex_96.Def_MetricVoting_Upstream_RepresentativeApproximation
import Definitions.hex_f6.hex_a7.Def_MetricVoting_Upstream_FiniteLayerCake
import Definitions.hex_42.hex_75.Def_MetricVoting_BiasedMetric_CharacterizationProof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Metric bounds for representative approximate Maximal lotteries

This file proves the Maximal-lottery component bounds used in the bounded
randomness construction.  The proof is a finite-sum version of Cai et al.,
Sections 5 and 7.  We use the rational two-hop choice `theta = 1/4`; this gives
the slightly weaker support bound `9` in place of `4 + sqrt 17`, but it is
still exactly strong enough for the published `3 + 28 epsilon` estimate.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal
open MetricVoting.BiasedMetric MeasureTheory Set

noncomputable section

universe u v

/-! ## Weighted finite Condorcet algebra -/

/-- Bilinear Condorcet payoff for arbitrary real candidate weights. -/
def weightedPayoff {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p q : C → Real) : Real :=
  ∑ a : C, p a * ∑ b : C, q b * pairwiseFraction sigma a b

/-- Restrict the real mass of a lottery to a candidate set. -/
def restrictedWeight {C : Type v} [Fintype C]
    (p : Lottery C) (A : Set C) (c : C) : Real :=
  by
    classical
    exact if c ∈ A then Lottery.realMass p c else 0

/-- Total lottery mass of a candidate set. -/
def candidateSetMass {C : Type v} [Fintype C]
    (p : Lottery C) (A : Set C) : Real :=
  ∑ c : C, restrictedWeight p A c

theorem restrictedWeight_nonneg {C : Type v} [Fintype C]
    (p : Lottery C) (A : Set C) (c : C) :
    0 ≤ restrictedWeight p A c := by
  unfold restrictedWeight
  split_ifs
  · exact Lottery.realMass_nonneg p c
  · exact le_rfl

theorem candidateSetMass_nonneg {C : Type v} [Fintype C]
    (p : Lottery C) (A : Set C) : 0 ≤ candidateSetMass p A := by
  exact Finset.sum_nonneg fun c _ ↦ restrictedWeight_nonneg p A c

theorem candidateSetMass_le_one {C : Type v} [Fintype C]
    (p : Lottery C) (A : Set C) : candidateSetMass p A ≤ 1 := by
  calc
    candidateSetMass p A ≤ ∑ c : C, Lottery.realMass p c := by
      apply Finset.sum_le_sum
      intro c _
      unfold restrictedWeight
      split_ifs
      · exact le_rfl
      · exact Lottery.realMass_nonneg p c
    _ = 1 := Lottery.sum_realMass_eq_one p

theorem restrictedWeight_add_compl {C : Type v} [Fintype C]
    (p : Lottery C) (A : Set C) (c : C) :
    restrictedWeight p A c + restrictedWeight p Aᶜ c =
      Lottery.realMass p c := by
  classical
  by_cases hc : c ∈ A <;> simp [restrictedWeight, hc]

theorem candidateSetMass_add_compl {C : Type v} [Fintype C]
    (p : Lottery C) (A : Set C) :
    candidateSetMass p A + candidateSetMass p Aᶜ = 1 := by
  unfold candidateSetMass
  rw [← Finset.sum_add_distrib]
  simp_rw [restrictedWeight_add_compl]
  exact Lottery.sum_realMass_eq_one p

theorem restrictedWeight_add_compl_fun {C : Type v} [Fintype C]
    (p : Lottery C) (A : Set C) :
    restrictedWeight p A + restrictedWeight p Aᶜ =
      Lottery.realMass p := by
  funext c
  exact restrictedWeight_add_compl p A c

theorem weightedPayoff_add_left {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p q r : C → Real) :
    weightedPayoff sigma (p + q) r =
      weightedPayoff sigma p r + weightedPayoff sigma q r := by
  unfold weightedPayoff
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem weightedPayoff_add_right {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p q r : C → Real) :
    weightedPayoff sigma p (q + r) =
      weightedPayoff sigma p q + weightedPayoff sigma p r := by
  unfold weightedPayoff
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]

/-- Constant-sum identity for arbitrary finite weights. -/
theorem weightedPayoff_add_reverse {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p q : C → Real) :
    weightedPayoff sigma p q + weightedPayoff sigma q p =
      (∑ a : C, p a) * (∑ b : C, q b) := by
  classical
  unfold weightedPayoff
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑ a : C, ∑ b : C, q a * (p b * pairwiseFraction sigma a b)) =
        ∑ a : C, ∑ b : C,
          q b * (p a * pairwiseFraction sigma b a) := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  calc
    ∑ a : C,
        ((∑ b : C, p a * (q b * pairwiseFraction sigma a b)) +
          ∑ b : C, q b * (p a * pairwiseFraction sigma b a)) =
        ∑ a : C, ∑ b : C, p a * q b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      calc
        p a * (q b * pairwiseFraction sigma a b) +
            q b * (p a * pairwiseFraction sigma b a) =
            p a * q b *
              (pairwiseFraction sigma a b + pairwiseFraction sigma b a) := by ring
        _ = p a * q b := by rw [pairwiseFraction_add_reverse]; ring
    _ = ∑ a : C, p a * (∑ b : C, q b) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = (∑ a : C, p a) * (∑ b : C, q b) := by
      exact (Finset.sum_mul Finset.univ p (∑ b : C, q b)).symm
    _ = ∑ b : C, (∑ a : C, p a) * q b := by
      exact Finset.mul_sum Finset.univ q (∑ a : C, p a)

theorem weightedPayoff_self {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : C → Real) :
    weightedPayoff sigma p p = (∑ a : C, p a) ^ 2 / 2 := by
  have h := weightedPayoff_add_reverse sigma p p
  nlinarith [sq_nonneg (∑ a : C, p a)]

theorem weightedPayoff_realMass_right {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p : C → Real) (q : Lottery C) :
    weightedPayoff sigma p (Lottery.realMass q) =
      ∑ a : C, p a * candidateAgainstLottery sigma a q := by
  rfl

/-! ## Maximal-lottery support -/

/-- Every pure candidate in the support of a maximal lottery has value one
half against that lottery. -/
theorem support_candidate_payoff_eq_half
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C)
    (hp : IsMaximalLottery sigma p) (j : C) (hj : 0 < Lottery.realMass p j) :
    candidateAgainstLottery sigma j p = 1 / 2 := by
  classical
  have hle : ∀ a : C, candidateAgainstLottery sigma a p ≤ 1 / 2 := by
    intro a
    have hmax := hp (PMF.pure a)
    have hsum := condorcetPayoff_add_reverse sigma p (PMF.pure a)
    rw [condorcetPayoff_pure_left] at hsum
    linarith
  have haverage :
      ∑ a : C, Lottery.realMass p a * candidateAgainstLottery sigma a p =
        1 / 2 := by
    change condorcetPayoff sigma p p = 1 / 2
    have hsum := condorcetPayoff_add_reverse sigma p p
    linarith
  by_contra hne
  have hjlt : candidateAgainstLottery sigma j p < 1 / 2 :=
    lt_of_le_of_ne (hle j) hne
  have hstrict :
      ∑ a : C, Lottery.realMass p a * candidateAgainstLottery sigma a p <
        ∑ a : C, Lottery.realMass p a * (1 / 2) := by
    apply Finset.sum_lt_sum
    · intro a _
      exact mul_le_mul_of_nonneg_left (hle a)
        (Lottery.realMass_nonneg p a)
    · exact ⟨j, Finset.mem_univ j,
        mul_lt_mul_of_pos_left hjlt hj⟩
  have hright : ∑ a : C, Lottery.realMass p a * (1 / 2) = 1 / 2 := by
    rw [← Finset.sum_mul, Lottery.sum_realMass_eq_one]
    ring
  rw [haverage, hright] at hstrict
  exact lt_irrefl _ hstrict

/-- The pairwise majority fractions satisfy the union-bound triangle
inequality. -/
theorem pairwiseFraction_triangle
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    (sigma : Profile V C) (a b c : C) :
    pairwiseFraction sigma a c ≤
      pairwiseFraction sigma a b + pairwiseFraction sigma b c := by
  classical
  by_cases hab : a = b
  · subst b
    rw [pairwiseFraction_self]
    linarith [pairwiseFraction_nonneg sigma a c]
  by_cases hbc : b = c
  · subst c
    rw [pairwiseFraction_self]
    linarith [pairwiseFraction_nonneg sigma a b]
  by_cases hac : a = c
  · subst c
    rw [pairwiseFraction_self]
    have hsum := pairwiseFraction_add_reverse sigma a b
    linarith
  rw [pairwiseFraction, if_neg hac, pairwiseFraction, if_neg hab,
    pairwiseFraction, if_neg hbc]
  unfold finiteAverage
  have hcard : (0 : Real) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right hcard).2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro voter _
  by_cases hacRank : Profile.RanksAbove sigma voter a c
  · have hor : Profile.RanksAbove sigma voter a b ∨
        Profile.RanksAbove sigma voter b c := by
      letI : LinearOrder C := sigma voter
      by_cases habRank : a < b
      · exact Or.inl habRank
      · exact Or.inr (lt_of_le_of_lt (le_of_not_gt habRank) hacRank)
    rcases hor with h | h
    · simp only [pairwiseVote, if_pos hacRank, if_pos h]
      split_ifs <;> norm_num
    · simp only [pairwiseVote, if_pos hacRank, if_pos h]
      split_ifs <;> norm_num
  · simp only [pairwiseVote, if_neg hacRank]
    split_ifs <;> norm_num

/-- A maximal lottery has the equilibrium cross-payoff identity on every
candidate cut, without introducing conditional PMFs. -/
theorem maximal_cross_payoff_eq_half_mul
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C)
    (hp : IsMaximalLottery sigma p) (A : Set C) :
    weightedPayoff sigma (restrictedWeight p A) (restrictedWeight p Aᶜ) =
      candidateSetMass p A * candidateSetMass p Aᶜ / 2 := by
  classical
  have htotal :
      weightedPayoff sigma (restrictedWeight p A) (Lottery.realMass p) =
        candidateSetMass p A / 2 := by
    rw [weightedPayoff_realMass_right]
    unfold candidateSetMass
    calc
      ∑ a : C, restrictedWeight p A a *
          candidateAgainstLottery sigma a p =
          ∑ a : C, restrictedWeight p A a * (1 / 2) := by
        apply Finset.sum_congr rfl
        intro a _
        unfold restrictedWeight
        by_cases ha : a ∈ A
        · rw [if_pos ha]
          by_cases hmass : Lottery.realMass p a = 0
          · simp [hmass]
          · have hmassPos : 0 < Lottery.realMass p a :=
              lt_of_le_of_ne (Lottery.realMass_nonneg p a) (Ne.symm hmass)
            rw [support_candidate_payoff_eq_half sigma p hp a hmassPos]
        · simp [ha]
      _ = (∑ a : C, restrictedWeight p A a) / 2 := by
        rw [← Finset.sum_mul]
        ring
  have hsplit :
      weightedPayoff sigma (restrictedWeight p A) (Lottery.realMass p) =
        weightedPayoff sigma (restrictedWeight p A) (restrictedWeight p A) +
          weightedPayoff sigma (restrictedWeight p A) (restrictedWeight p Aᶜ) := by
    rw [← weightedPayoff_add_right,
      restrictedWeight_add_compl_fun]
  have hself := weightedPayoff_self sigma (restrictedWeight p A)
  rw [show ∑ a : C, restrictedWeight p A a = candidateSetMass p A by rfl]
    at hself
  have hmass := candidateSetMass_add_compl p A
  rw [htotal, hself] at hsplit
  calc
    weightedPayoff sigma (restrictedWeight p A) (restrictedWeight p Aᶜ) =
        candidateSetMass p A / 2 - candidateSetMass p A ^ 2 / 2 := by
      linarith
    _ = candidateSetMass p A * candidateSetMass p Aᶜ / 2 := by
      have hcompl : candidateSetMass p Aᶜ = 1 - candidateSetMass p A := by
        linarith [hmass]
      rw [hcompl]
      ring

/-- Payoff of a pure candidate against the mass of `p` in `A`. -/
def candidateAgainstSet {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (j : C) (p : Lottery C) (A : Set C) : Real :=
  ∑ a : C, restrictedWeight p A a * pairwiseFraction sigma j a

/-- Payoff of the mass of `p` in `A` against a pure candidate. -/
def setAgainstCandidate {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p : Lottery C) (A : Set C) (o : C) : Real :=
  ∑ a : C, restrictedWeight p A a * pairwiseFraction sigma a o

theorem candidateAgainstSet_add_compl
    {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    (sigma : Profile V C) (j : C) (p : Lottery C) (A : Set C) :
    candidateAgainstSet sigma j p A + candidateAgainstSet sigma j p Aᶜ =
      candidateAgainstLottery sigma j p := by
  classical
  unfold candidateAgainstSet candidateAgainstLottery
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← add_mul, restrictedWeight_add_compl]

theorem setAgainstCandidate_add_compl
    {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (A : Set C) (o : C) :
    setAgainstCandidate sigma p A o + setAgainstCandidate sigma p Aᶜ o =
      ∑ a : C, Lottery.realMass p a * pairwiseFraction sigma a o := by
  classical
  unfold setAgainstCandidate
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← add_mul, restrictedWeight_add_compl]

/-- Averaged tournament triangle with a pure candidate on the left. -/
theorem candidateAgainstSet_cut_triangle
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (j : C) (p : Lottery C) (A B : Set C) :
    candidateSetMass p B * candidateAgainstSet sigma j p A ≤
      candidateSetMass p A * candidateAgainstSet sigma j p B +
        weightedPayoff sigma (restrictedWeight p B) (restrictedWeight p A) := by
  classical
  unfold candidateSetMass candidateAgainstSet weightedPayoff
  calc
    (∑ c : C, restrictedWeight p B c) *
        (∑ a : C, restrictedWeight p A a * pairwiseFraction sigma j a) =
        ∑ b : C, ∑ a : C,
          restrictedWeight p B b * restrictedWeight p A a *
            pairwiseFraction sigma j a := by
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ ∑ b : C, ∑ a : C,
          restrictedWeight p B b * restrictedWeight p A a *
            (pairwiseFraction sigma j b + pairwiseFraction sigma b a) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left
        (pairwiseFraction_triangle sigma j b a)
        (mul_nonneg (restrictedWeight_nonneg p B b)
          (restrictedWeight_nonneg p A a))
    _ = (∑ c : C, restrictedWeight p A c) *
          (∑ a : C, restrictedWeight p B a * pairwiseFraction sigma j a) +
        ∑ a : C, restrictedWeight p B a *
          ∑ b : C, restrictedWeight p A b * pairwiseFraction sigma a b := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      apply congrArg₂ (.+.)
      · calc
          ∑ b : C, ∑ a : C,
              restrictedWeight p B b * restrictedWeight p A a *
                pairwiseFraction sigma j b =
              (∑ b : C, restrictedWeight p B b *
                pairwiseFraction sigma j b) *
                (∑ a : C, restrictedWeight p A a) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
          _ = (∑ c : C, restrictedWeight p A c) *
              (∑ a : C, restrictedWeight p B a *
                pairwiseFraction sigma j a) := by ring
      · apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring

/-- Averaged tournament triangle with a pure candidate on the right. -/
theorem setAgainstCandidate_cut_triangle
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (A B : Set C) (o : C) :
    candidateSetMass p B * setAgainstCandidate sigma p A o ≤
      candidateSetMass p A * setAgainstCandidate sigma p B o +
        weightedPayoff sigma (restrictedWeight p A) (restrictedWeight p B) := by
  classical
  unfold candidateSetMass setAgainstCandidate weightedPayoff
  calc
    (∑ c : C, restrictedWeight p B c) *
        (∑ a : C, restrictedWeight p A a * pairwiseFraction sigma a o) =
        ∑ a : C, ∑ b : C,
          restrictedWeight p A a * restrictedWeight p B b *
            pairwiseFraction sigma a o := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ ∑ a : C, ∑ b : C,
          restrictedWeight p A a * restrictedWeight p B b *
            (pairwiseFraction sigma a b + pairwiseFraction sigma b o) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left
        (pairwiseFraction_triangle sigma a b o)
        (mul_nonneg (restrictedWeight_nonneg p A a)
          (restrictedWeight_nonneg p B b))
    _ = (∑ a : C, restrictedWeight p A a *
          ∑ b : C, restrictedWeight p B b * pairwiseFraction sigma a b) +
        (∑ c : C, restrictedWeight p A c) *
          (∑ a : C, restrictedWeight p B a * pairwiseFraction sigma a o) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hfirst :
          (∑ a : C, ∑ b : C,
              restrictedWeight p A a * restrictedWeight p B b *
                pairwiseFraction sigma a b) =
            ∑ a : C, restrictedWeight p A a *
              ∑ b : C, restrictedWeight p B b *
                pairwiseFraction sigma a b := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      have hsecond :
          (∑ a : C, ∑ b : C,
              restrictedWeight p A a * restrictedWeight p B b *
                pairwiseFraction sigma b o) =
            (∑ a : C, restrictedWeight p A a) *
              (∑ b : C, restrictedWeight p B b *
                pairwiseFraction sigma b o) := by
        calc
          ∑ a : C, ∑ b : C,
              restrictedWeight p A a * restrictedWeight p B b *
                pairwiseFraction sigma b o =
              ∑ a : C, restrictedWeight p A a *
                (∑ b : C, restrictedWeight p B b *
                  pairwiseFraction sigma b o) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring
          _ = (∑ a : C, restrictedWeight p A a) *
              (∑ b : C, restrictedWeight p B b *
                pairwiseFraction sigma b o) := by
            exact (Finset.sum_mul Finset.univ (restrictedWeight p A)
              (∑ b : C, restrictedWeight p B b *
                pairwiseFraction sigma b o)).symm
      rw [hfirst, hsecond]
    _ = (∑ c : C, restrictedWeight p A c) *
          (∑ a : C, restrictedWeight p B a * pairwiseFraction sigma a o) +
        ∑ a : C, restrictedWeight p A a *
          ∑ b : C, restrictedWeight p B b * pairwiseFraction sigma a b := by
      ring

/-- A maximal-lottery support candidate has a two-hop path to every reference,
with both pairwise fractions at least `1/4`. -/
theorem exists_support_twoHop_quarter
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C)
    (hp : IsMaximalLottery sigma p) (j o : C)
    (hj : 0 < Lottery.realMass p j) :
    ∃ k : C, (1 : Real) / 4 ≤ pairwiseFraction sigma j k ∧
      (1 : Real) / 4 ≤ pairwiseFraction sigma k o := by
  classical
  by_contra hnone
  push Not at hnone
  let X : Set C := {k | (1 : Real) / 4 ≤ pairwiseFraction sigma k o}
  let Y : Set C := {k | (1 : Real) / 4 ≤ pairwiseFraction sigma j k}
  have hXY : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro k hkX hkY
    exact (not_lt_of_ge hkX) (hnone k hkY)
  let xMass := candidateSetMass p X
  let yMass := candidateSetMass p Y
  have hxNonneg : 0 ≤ xMass := candidateSetMass_nonneg p X
  have hyNonneg : 0 ≤ yMass := candidateSetMass_nonneg p Y
  have hxUpper : xMass ≤ 1 := candidateSetMass_le_one p X
  have hyUpper : yMass ≤ 1 := candidateSetMass_le_one p Y
  have hxLarge : 1 / 2 < xMass := by
    by_contra hnot
    have hxLe : xMass ≤ 1 / 2 := le_of_not_gt hnot
    have hmassSplit := candidateSetMass_add_compl p X
    change xMass + candidateSetMass p Xᶜ = 1 at hmassSplit
    have hcomp : candidateSetMass p Xᶜ = 1 - xMass := by
      linarith
    have hcompPos : 0 < candidateSetMass p Xᶜ := by
      rw [hcomp]
      linarith
    have houtside :
        setAgainstCandidate sigma p Xᶜ o <
          (1 / 4 : Real) * candidateSetMass p Xᶜ := by
      unfold setAgainstCandidate candidateSetMass
      rw [Finset.mul_sum]
      have hex : ∃ a ∈ (Finset.univ : Finset C),
          0 < restrictedWeight p Xᶜ a :=
        (Finset.sum_pos_iff_of_nonneg
          (fun a _ ↦ restrictedWeight_nonneg p Xᶜ a)).mp hcompPos
      apply Finset.sum_lt_sum
      · intro a _
        by_cases ha : a ∈ Xᶜ
        · have haNot : a ∉ X := ha
          change ¬((1 : Real) / 4 ≤ pairwiseFraction sigma a o) at haNot
          simpa [mul_comm] using
            (mul_le_mul_of_nonneg_left (le_of_not_ge haNot)
              (restrictedWeight_nonneg p Xᶜ a))
        · simp [restrictedWeight, ha]
      · obtain ⟨a, _haUniv, haPos⟩ := hex
        have ha : a ∈ Xᶜ := by
          by_contra ha
          simp [restrictedWeight, ha] at haPos
        have haNot : a ∉ X := ha
        change ¬((1 : Real) / 4 ≤ pairwiseFraction sigma a o) at haNot
        exact ⟨a, Finset.mem_univ a, by
          simpa [mul_comm] using
            (mul_lt_mul_of_pos_left (lt_of_not_ge haNot) haPos)⟩
    have htotal := hp (PMF.pure o)
    rw [condorcetPayoff_pure_right] at htotal
    have hsplit := setAgainstCandidate_add_compl sigma p X o
    have htriangle :=
      setAgainstCandidate_cut_triangle sigma p X Xᶜ o
    have hcross := maximal_cross_payoff_eq_half_mul sigma p hp X
    change candidateSetMass p Xᶜ * setAgainstCandidate sigma p X o ≤
      xMass * setAgainstCandidate sigma p Xᶜ o +
        weightedPayoff sigma (restrictedWeight p X) (restrictedWeight p Xᶜ)
      at htriangle
    change weightedPayoff sigma (restrictedWeight p X) (restrictedWeight p Xᶜ) =
      xMass * candidateSetMass p Xᶜ / 2 at hcross
    rw [hcross] at htriangle
    nlinarith [sq_nonneg (candidateSetMass p Xᶜ)]
  have hyLarge : 1 / 2 < yMass := by
    by_contra hnot
    have hyLe : yMass ≤ 1 / 2 := le_of_not_gt hnot
    have hmassSplit := candidateSetMass_add_compl p Y
    change yMass + candidateSetMass p Yᶜ = 1 at hmassSplit
    have hcomp : candidateSetMass p Yᶜ = 1 - yMass := by
      linarith
    have hcompPos : 0 < candidateSetMass p Yᶜ := by
      rw [hcomp]
      linarith
    have houtside :
        candidateAgainstSet sigma j p Yᶜ <
          (1 / 4 : Real) * candidateSetMass p Yᶜ := by
      unfold candidateAgainstSet candidateSetMass
      rw [Finset.mul_sum]
      have hex : ∃ a ∈ (Finset.univ : Finset C),
          0 < restrictedWeight p Yᶜ a :=
        (Finset.sum_pos_iff_of_nonneg
          (fun a _ ↦ restrictedWeight_nonneg p Yᶜ a)).mp hcompPos
      apply Finset.sum_lt_sum
      · intro a _
        by_cases ha : a ∈ Yᶜ
        · have haNot : a ∉ Y := ha
          change ¬((1 : Real) / 4 ≤ pairwiseFraction sigma j a) at haNot
          simpa [mul_comm] using
            (mul_le_mul_of_nonneg_left (le_of_not_ge haNot)
              (restrictedWeight_nonneg p Yᶜ a))
        · simp [restrictedWeight, ha]
      · obtain ⟨a, _haUniv, haPos⟩ := hex
        have ha : a ∈ Yᶜ := by
          by_contra ha
          simp [restrictedWeight, ha] at haPos
        have haNot : a ∉ Y := ha
        change ¬((1 : Real) / 4 ≤ pairwiseFraction sigma j a) at haNot
        exact ⟨a, Finset.mem_univ a, by
          simpa [mul_comm] using
            (mul_lt_mul_of_pos_left (lt_of_not_ge haNot) haPos)⟩
    have htotal := support_candidate_payoff_eq_half sigma p hp j hj
    have hsplit := candidateAgainstSet_add_compl sigma j p Y
    have htriangle := candidateAgainstSet_cut_triangle sigma j p Y Yᶜ
    have hcross := maximal_cross_payoff_eq_half_mul sigma p hp Yᶜ
    simp only [compl_compl] at hcross
    change candidateSetMass p Yᶜ * candidateAgainstSet sigma j p Y ≤
      yMass * candidateAgainstSet sigma j p Yᶜ +
        weightedPayoff sigma (restrictedWeight p Yᶜ) (restrictedWeight p Y)
      at htriangle
    change weightedPayoff sigma (restrictedWeight p Yᶜ) (restrictedWeight p Y) =
      candidateSetMass p Yᶜ * yMass / 2 at hcross
    rw [hcross] at htriangle
    nlinarith [sq_nonneg (candidateSetMass p Yᶜ)]
  have hsumMass : xMass + yMass ≤ 1 := by
    unfold xMass yMass candidateSetMass restrictedWeight
    calc
      (∑ c : C, if c ∈ X then Lottery.realMass p c else 0) +
          (∑ c : C, if c ∈ Y then Lottery.realMass p c else 0) =
          ∑ c : C,
            ((if c ∈ X then Lottery.realMass p c else 0) +
              if c ∈ Y then Lottery.realMass p c else 0) := by
            rw [Finset.sum_add_distrib]
      _ ≤ ∑ c : C, Lottery.realMass p c := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hcX : c ∈ X
        · have hcY : c ∉ Y := Set.disjoint_left.1 hXY hcX
          simp [hcX, hcY]
        · by_cases hcY : c ∈ Y <;>
            simp [hcX, hcY, Lottery.realMass_nonneg p c]
      _ = 1 := Lottery.sum_realMass_eq_one p
  linarith

/-! ## The support-cost bound used by the approximation argument -/

private theorem finiteAverage_le_of_forall_maximal
    {V : Type u} [Fintype V] [Nonempty V]
    {f g : V → ℝ} (h : ∀ voter, f voter ≤ g voter) :
    finiteAverage f ≤ finiteAverage g := by
  unfold finiteAverage
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun voter _ ↦ h voter) (by positivity)

/-- At threshold `1/4`, the balanced two-hop argument bounds the target
cutoff by four denominator units.  This is the finite-average specialization
of the two-hop comparison used in Cai et al. -/
theorem candidateCutoffAverage_le_four_mul_denominator_of_twoHop_quarter
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (o j k : C)
    (hoj : o ≠ j) (hjk : j ≠ k) (hko : k ≠ o)
    (hxo : x o = 0)
    (hjkVote : (1 : ℝ) / 4 ≤ pairwiseFraction sigma j k)
    (hkoVote : (1 : ℝ) / 4 ≤ pairwiseFraction sigma k o) :
    candidateCutoffAverage sigma x j ≤
      4 * biasedDenominator sigma x := by
  let t : ℝ := x k
  let delta : ℝ := max (x j - x k) 0
  have ht : 0 ≤ t := x.nonnegative k
  have hdelta : 0 ≤ delta := le_max_right _ _
  have hxj_le : x j ≤ t + delta := by
    dsimp [t, delta]
    linarith [le_max_left (x j - x k) 0]
  have hcutoffPointwise : ∀ voter : V,
      ellCutoff sigma x voter j ≤
        (t + delta) * pairwiseVote sigma voter o j := by
    intro voter
    by_cases hrank : Profile.RanksAbove sigma voter o j
    · rw [pairwiseVote, if_pos hrank, mul_one]
      exact (ellCutoff_le_coordinate sigma x voter j).trans hxj_le
    · have hobad : o ∈ badCandidates sigma voter j :=
        (mem_badCandidates_iff sigma voter j o).2 hrank
      have hcutZero : ellCutoff sigma x voter j = 0 := by
        apply le_antisymm
        · exact (Finset.inf'_le x hobad).trans_eq hxo
        · exact ellCutoff_nonnegative sigma x voter j
      simp [pairwiseVote, hrank, hcutZero]
  have hcutoffAverage :
      candidateCutoffAverage sigma x j ≤
        (t + delta) * pairwiseFraction sigma o j := by
    rw [pairwiseFraction, if_neg hoj]
    unfold candidateCutoffAverage
    calc
      finiteAverage (fun voter ↦ ellCutoff sigma x voter j) ≤
          finiteAverage (fun voter ↦
            (t + delta) * pairwiseVote sigma voter o j) :=
        finiteAverage_le_of_forall_maximal hcutoffPointwise
      _ = (t + delta) *
          finiteAverage (pairwiseVote sigma · o j) := by
        unfold finiteAverage
        rw [← Finset.mul_sum]
        ring
  have hgapPointwise : ∀ voter : V,
      t * pairwiseVote sigma voter k o +
          delta * pairwiseVote sigma voter j k ≤
        voterGap sigma x voter := by
    intro voter
    by_cases hkoRank : Profile.RanksAbove sigma voter k o
    · have hgapKO := pairGap_le_voterGap sigma x voter k o
      have htGap : t ≤ voterGap sigma x voter := by
        simpa [t, pairGap, hkoRank, hxo, max_eq_left ht] using hgapKO
      by_cases hjkRank : Profile.RanksAbove sigma voter j k
      · have hjoRank : Profile.RanksAbove sigma voter j o :=
          Preference.ranksAbove_trans (sigma voter) hjkRank hkoRank
        have hgapJO := pairGap_le_voterGap sigma x voter j o
        have hxjGap : x j ≤ voterGap sigma x voter := by
          simpa [pairGap, hjoRank, hxo,
            max_eq_left (x.nonnegative j)] using hgapJO
        simp only [pairwiseVote, if_pos hkoRank, if_pos hjkRank, mul_one]
        dsimp [delta]
        by_cases hxt : x j ≤ t
        · rw [max_eq_right (sub_nonpos.mpr hxt), add_zero]
          exact htGap
        · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hxt))]
          linarith
      · simp only [pairwiseVote, if_pos hkoRank, if_neg hjkRank,
          mul_one, mul_zero, add_zero]
        exact htGap
    · by_cases hjkRank : Profile.RanksAbove sigma voter j k
      · have hgapJK := pairGap_le_voterGap sigma x voter j k
        simp only [pairwiseVote, if_neg hkoRank, if_pos hjkRank,
          mul_zero, zero_add, mul_one]
        simpa [delta, pairGap, hjkRank] using hgapJK
      · simp only [pairwiseVote, if_neg hkoRank, if_neg hjkRank,
          mul_zero, zero_add]
        exact voterGap_nonnegative sigma x voter
  have hgapAverage :
      t * pairwiseFraction sigma k o +
          delta * pairwiseFraction sigma j k ≤
        biasedDenominator sigma x := by
    rw [pairwiseFraction, if_neg hko, pairwiseFraction, if_neg hjk,
      biasedDenominator_eq_finiteAverage_voterGap]
    calc
      t * finiteAverage (pairwiseVote sigma · k o) +
          delta * finiteAverage (pairwiseVote sigma · j k) =
        finiteAverage (fun voter ↦
          t * pairwiseVote sigma voter k o +
            delta * pairwiseVote sigma voter j k) := by
        unfold finiteAverage
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      _ ≤ finiteAverage (voterGap sigma x) :=
        finiteAverage_le_of_forall_maximal hgapPointwise
  have hreverseKO :
      pairwiseFraction sigma o j ≤
        4 * pairwiseFraction sigma k o := by
    have hle := pairwiseFraction_le_one sigma o j
    nlinarith
  have hreverseJK :
      pairwiseFraction sigma o j ≤
        4 * pairwiseFraction sigma j k := by
    have hle := pairwiseFraction_le_one sigma o j
    nlinarith
  have hweighted :
      (t + delta) * pairwiseFraction sigma o j ≤
        4 * (t * pairwiseFraction sigma k o +
          delta * pairwiseFraction sigma j k) := by
    have hfirst := mul_le_mul_of_nonneg_left hreverseKO ht
    have hsecond := mul_le_mul_of_nonneg_left hreverseJK hdelta
    nlinarith
  calc
    candidateCutoffAverage sigma x j ≤
        (t + delta) * pairwiseFraction sigma o j := hcutoffAverage
    _ ≤ 4 * (t * pairwiseFraction sigma k o +
        delta * pairwiseFraction sigma j k) := hweighted
    _ ≤ 4 * biasedDenominator sigma x :=
      mul_le_mul_of_nonneg_left hgapAverage (by norm_num)

/-- Balanced two-hop social-cost comparison at the quarter thresholds. -/
theorem twoHop_quarter_socialCost_le_nine
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (j k o : C)
    (hjkVote : (1 : ℝ) / 4 ≤ pairwiseFraction sigma j k)
    (hkoVote : (1 : ℝ) / 4 ≤ pairwiseFraction sigma k o) :
    candidateSocialCost d j ≤ 9 * candidateSocialCost d o := by
  by_cases hjo : j = o
  · subst o
    exact le_mul_of_one_le_left (candidateSocialCost_nonneg d j) (by norm_num)
  by_cases hjk : j = k
  · subst k
    have h := oneHop_socialCost_le d j o ((1 : ℝ) / 4)
      (by norm_num) (by norm_num) hkoVote
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (candidateSocialCost_nonneg d o))
  by_cases hko : k = o
  · subst o
    have h := oneHop_socialCost_le d j k ((1 : ℝ) / 4)
      (by norm_num) (by norm_num) hjkVote
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (candidateSocialCost_nonneg d k))
  have hoj : o ≠ j := Ne.symm hjo
  by_cases hradiusZero : candidateRadius d o = 0
  · rw [candidateSocialCost_eq_reference_of_radius_eq_zero
      d o j hradiusZero]
    exact le_mul_of_one_le_left (candidateSocialCost_nonneg d o) (by norm_num)
  · have hradius : 0 < candidateRadius d o :=
      lt_of_le_of_ne (candidateRadius_nonnegative d o) (Ne.symm hradiusZero)
    let x := normalizedDistanceVector d o hradius
    have hxo : x o = 0 := by simp [x]
    have hcutoff :=
      candidateCutoffAverage_le_four_mul_denominator_of_twoHop_quarter
        sigma x o j k hoj hjk hko hxo hjkVote hkoVote
    have hcostExcess :=
      candidateSocialCost_sub_reference_le_scaled_cutoffAverage
        d o hradius j
    have hdenominator :=
      radius_mul_biasedDenominator_le_two_candidateSocialCost
        d o hradius
    have hscaledCutoff :
        candidateRadius d o * candidateCutoffAverage sigma x j ≤
          8 * candidateSocialCost d o := by
      calc
        candidateRadius d o * candidateCutoffAverage sigma x j ≤
            candidateRadius d o * (4 * biasedDenominator sigma x) :=
          mul_le_mul_of_nonneg_left hcutoff hradius.le
        _ = 4 * (candidateRadius d o * biasedDenominator sigma x) := by ring
        _ ≤ 4 * (2 * candidateSocialCost d o) :=
          mul_le_mul_of_nonneg_left hdenominator (by norm_num)
        _ = 8 * candidateSocialCost d o := by ring
    have := hcostExcess.trans hscaledCutoff
    linarith

/-- Every candidate in the support of a maximal lottery has social cost at
most nine times that of an arbitrary reference candidate. -/
theorem maximal_support_candidateSocialCost_le_nine
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Lottery C) (hp : IsMaximalLottery sigma p)
    (j : C) (hj : 0 < Lottery.realMass p j)
    (d : ConsistentPseudoMetric sigma) (o : C) :
    candidateSocialCost d j ≤ 9 * candidateSocialCost d o := by
  obtain ⟨k, hjk, hko⟩ := exists_support_twoHop_quarter sigma p hp j o hj
  exact twoHop_quarter_socialCost_le_nine d j k o hjk hko

/-! ## Pointwise representative-approximation inequalities -/

theorem restricted_pairwisePayoff_eq_finiteAverage
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (A : Set C) (j : C)
    (hj : j ∉ A) :
    (∑ a : C, restrictedWeight p A a * pairwiseFraction sigma a j) =
      finiteAverage fun voter ↦
        ∑ a : C, restrictedWeight p A a * pairwiseVote sigma voter a j := by
  classical
  calc
    (∑ a : C, restrictedWeight p A a * pairwiseFraction sigma a j) =
        ∑ a : C, restrictedWeight p A a *
          finiteAverage (fun voter ↦ pairwiseVote sigma voter a j) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ A
      · have haj : a ≠ j := fun h ↦ hj (h ▸ ha)
        rw [pairwiseFraction, if_neg haj]
      · simp [restrictedWeight, ha]
    _ = finiteAverage fun voter ↦
        ∑ a : C, restrictedWeight p A a * pairwiseVote sigma voter a j := by
      unfold finiteAverage
      simp_rw [mul_div]
      rw [← Finset.sum_div]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]

/-- The unanimous-set fraction is no larger than the payoff of a random
candidate drawn from the restricted mass. -/
theorem mass_mul_preferenceFraction_le_restricted_pairwise
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (A : Set C) (j : C)
    (hj : j ∉ A) :
    candidateSetMass p A * preferenceFraction sigma A j ≤
      ∑ a : C, restrictedWeight p A a * pairwiseFraction sigma a j := by
  classical
  rw [restricted_pairwisePayoff_eq_finiteAverage sigma p A j hj]
  unfold preferenceFraction finiteAverage
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  rw [mul_div, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hcard.le
  apply Finset.sum_le_sum
  intro voter _
  by_cases hv : ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j
  · rw [if_pos hv, mul_one]
    unfold candidateSetMass
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : a ∈ A
    · rw [pairwiseVote, if_pos (hv a ha), mul_one]
    · simp [restrictedWeight, ha]
  · rw [if_neg hv, mul_zero]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg (restrictedWeight_nonneg p A a)
        (by simp [pairwiseVote]; split_ifs <;> norm_num)

/-- The threshold numerator, multiplied by lower-level-set mass, is bounded
by the Condorcet payoff across the corresponding cut. -/
theorem ell_mul_lowerMass_le_crossPayoff
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C)
    (x : NormalizedVector C) (t : ℝ) :
    candidateSetMass p (lowerLevelSet x t) * ell sigma p x t ≤
      weightedPayoff sigma
        (restrictedWeight p (lowerLevelSet x t))
        (restrictedWeight p (lowerLevelSet x t)ᶜ) := by
  classical
  let A := lowerLevelSet x t
  unfold ell weightedPayoff
  rw [Finset.mul_sum]
  have hswap :
      (∑ a : C, restrictedWeight p A a *
          ∑ j : C, restrictedWeight p Aᶜ j * pairwiseFraction sigma a j) =
        ∑ j : C, restrictedWeight p Aᶜ j *
          ∑ a : C, restrictedWeight p A a * pairwiseFraction sigma a j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hswap]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ A
  · simp [A, hj, restrictedWeight]
  · rw [if_neg hj]
    have hbase := mass_mul_preferenceFraction_le_restricted_pairwise
      sigma p A j hj
    have hmassj := Lottery.realMass_nonneg p j
    calc
      candidateSetMass p A *
          (preferenceFraction sigma A j * Lottery.realMass p j) =
          (candidateSetMass p A * preferenceFraction sigma A j) *
            Lottery.realMass p j := by ring
      _ ≤ (∑ a : C, restrictedWeight p A a *
          pairwiseFraction sigma a j) * Lottery.realMass p j :=
        mul_le_mul_of_nonneg_right hbase hmassj
      _ = restrictedWeight p Aᶜ j *
          ∑ a : C, restrictedWeight p A a *
            pairwiseFraction sigma a j := by
        simp [restrictedWeight, hj]
        ring

/-- Representative approximate maximality bounds the payoff across every
candidate cut. -/
theorem representative_crossPayoff_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (delta : ℝ)
    (hp : IsRepresentativeApproxMaximal sigma delta p) (A : Set C) :
    weightedPayoff sigma (restrictedWeight p A) (restrictedWeight p Aᶜ) ≤
      candidateSetMass p A * candidateSetMass p Aᶜ / 2 +
        delta * candidateSetMass p A := by
  classical
  obtain ⟨_pMax, _hmax, _hsupport, hpure⟩ := hp
  have htotal :
      weightedPayoff sigma (restrictedWeight p A) (Lottery.realMass p) ≤
        candidateSetMass p A * (1 / 2 + delta) := by
    rw [weightedPayoff_realMass_right]
    unfold candidateSetMass
    calc
      ∑ a : C, restrictedWeight p A a *
          candidateAgainstLottery sigma a p ≤
          ∑ a : C, restrictedWeight p A a * (1 / 2 + delta) := by
        apply Finset.sum_le_sum
        intro a _
        exact mul_le_mul_of_nonneg_left (hpure a)
          (restrictedWeight_nonneg p A a)
      _ = (∑ a : C, restrictedWeight p A a) * (1 / 2 + delta) := by
        rw [Finset.sum_mul]
  have hsplit :
      weightedPayoff sigma (restrictedWeight p A) (Lottery.realMass p) =
        weightedPayoff sigma (restrictedWeight p A) (restrictedWeight p A) +
          weightedPayoff sigma (restrictedWeight p A) (restrictedWeight p Aᶜ) := by
    rw [← weightedPayoff_add_right, restrictedWeight_add_compl_fun]
  have hself := weightedPayoff_self sigma (restrictedWeight p A)
  rw [show ∑ a : C, restrictedWeight p A a = candidateSetMass p A by rfl]
    at hself
  have hmass := candidateSetMass_add_compl p A
  rw [hsplit, hself] at htotal
  calc
    weightedPayoff sigma (restrictedWeight p A) (restrictedWeight p Aᶜ) ≤
        candidateSetMass p A * (1 / 2 + delta) -
          candidateSetMass p A ^ 2 / 2 := by linarith
    _ = candidateSetMass p A * candidateSetMass p Aᶜ / 2 +
        delta * candidateSetMass p A := by
      have hcompl : candidateSetMass p Aᶜ = 1 - candidateSetMass p A := by
        linarith
      rw [hcompl]
      ring

/-- The threshold numerator is bounded by the payoff of any member of the
lower level set against the lottery. -/
theorem ell_le_candidateAgainstLottery_of_mem
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (t : ℝ) (o : C) (ho : o ∈ lowerLevelSet x t) :
    ell sigma p x t ≤ candidateAgainstLottery sigma o p := by
  classical
  unfold ell candidateAgainstLottery
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ lowerLevelSet x t
  · rw [if_pos hj]
    exact mul_nonneg (Lottery.realMass_nonneg p j)
      (pairwiseFraction_nonneg sigma o j)
  · rw [if_neg hj]
    have hoj : o ≠ j := fun h ↦ hj (h ▸ ho)
    have hpref := preferenceFraction_le_pairwiseFraction_of_mem
      sigma (lowerLevelSet x t) o j ho hoj
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_right hpref (Lottery.realMass_nonneg p j))

/-- A voter preferring a positive-coordinate candidate to a coordinate-zero
reference witnesses a voter gap above every smaller threshold. -/
theorem pairwiseFraction_le_tailFraction_of_zero_lt_coordinate
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (o c : C) (t : ℝ)
    (hxo : x o = 0) (ht : 0 ≤ t) (htc : t < x c) :
    pairwiseFraction sigma c o ≤ tailFraction sigma x t := by
  classical
  have hco : c ≠ o := by
    intro h
    subst c
    linarith
  rw [pairwiseFraction, if_neg hco]
  unfold tailFraction finiteAverage
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  apply div_le_div_of_nonneg_right _ hcard.le
  apply Finset.sum_le_sum
  intro voter _
  by_cases hrank : Profile.RanksAbove sigma voter c o
  · have hxc : 0 ≤ x c := x.nonnegative c
    have hpair : t < pairGap sigma x voter (c, o) := by
      simp only [pairGap, if_pos hrank, hxo, sub_zero, max_eq_left hxc]
      exact htc
    have hgap : t < voterGap sigma x voter :=
      hpair.trans_le (pairGap_le_voterGap sigma x voter c o)
    rw [pairwiseVote, if_pos hrank, if_pos hgap]
  · rw [pairwiseVote, if_neg hrank]
    split_ifs <;> norm_num

/-- The payoff of the candidates strictly above a threshold against a
coordinate-zero reference is bounded by their mass times the voter-gap tail. -/
theorem upperSetAgainstCandidate_le_mass_mul_tailFraction
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (o : C) (hxo : x o = 0) (t : ℝ) (ht : 0 ≤ t) :
    setAgainstCandidate sigma p (lowerLevelSet x t)ᶜ o ≤
      candidateSetMass p (lowerLevelSet x t)ᶜ * tailFraction sigma x t := by
  classical
  unfold setAgainstCandidate candidateSetMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : c ∈ (lowerLevelSet x t)ᶜ
  · have htc : t < x c := by simpa [mem_lowerLevelSet] using hc
    exact mul_le_mul_of_nonneg_left
      (pairwiseFraction_le_tailFraction_of_zero_lt_coordinate
        sigma x o c t hxo ht htc)
      (restrictedWeight_nonneg p (lowerLevelSet x t)ᶜ c)
  · simp [restrictedWeight, hc]

/-- A pure candidate's payoff and the reverse payoff of the lottery have
constant sum one. -/
theorem candidateAgainstLottery_add_reverse
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (o : C) (p : Lottery C) :
    candidateAgainstLottery sigma o p +
        (∑ c : C, Lottery.realMass p c * pairwiseFraction sigma c o) = 1 := by
  classical
  have h := condorcetPayoff_add_reverse sigma (PMF.pure o) p
  rw [condorcetPayoff_pure_left] at h
  have hpure : condorcetPayoff sigma p (PMF.pure o) =
      ∑ c : C, Lottery.realMass p c * pairwiseFraction sigma c o := by
    unfold condorcetPayoff
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_eq_single o]
    · simp [Lottery.realMass]
    · intro b _ hbo
      simp [Lottery.realMass, PMF.pure_apply, hbo]
    · simp
  rw [hpure] at h
  exact h

theorem setAgainstCandidate_nonneg
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (A : Set C) (o : C) :
    0 ≤ setAgainstCandidate sigma p A o := by
  unfold setAgainstCandidate
  exact Finset.sum_nonneg fun c _ ↦
    mul_nonneg (restrictedWeight_nonneg p A c)
      (pairwiseFraction_nonneg sigma c o)

theorem setAgainstCandidate_le_mass
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (A : Set C) (o : C) :
    setAgainstCandidate sigma p A o ≤ candidateSetMass p A := by
  unfold setAgainstCandidate candidateSetMass
  apply Finset.sum_le_sum
  intro c _
  calc
    restrictedWeight p A c * pairwiseFraction sigma c o ≤
        restrictedWeight p A c * 1 :=
      mul_le_mul_of_nonneg_left (pairwiseFraction_le_one sigma c o)
        (restrictedWeight_nonneg p A c)
    _ = restrictedWeight p A c := mul_one _

/-- Pointwise estimate for a representative approximate Maximal lottery at
every threshold whose strict upper set has mass larger than `epsilon`. -/
theorem representative_ell_bounds_of_upperMass_gt
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (o : C) (hxo : x o = 0) (epsilon t : ℝ)
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (ht : 0 ≤ t)
    (hp : IsRepresentativeApproxMaximal sigma (epsilon ^ 2) p)
    (hupper : epsilon < candidateSetMass p (lowerLevelSet x t)ᶜ) :
    ell sigma p x t ≤ 1 / 2 + 2 * epsilon ∧
      ell sigma p x t ≤ tailFraction sigma x t + 2 * epsilon := by
  classical
  let A : Set C := lowerLevelSet x t
  let a : ℝ := candidateSetMass p A
  let b : ℝ := candidateSetMass p Aᶜ
  let L : ℝ := ell sigma p x t
  let r : ℝ := tailFraction sigma x t
  let cross : ℝ := weightedPayoff sigma
    (restrictedWeight p A) (restrictedWeight p Aᶜ)
  let uA : ℝ := setAgainstCandidate sigma p A o
  let uB : ℝ := setAgainstCandidate sigma p Aᶜ o
  have ha0 : 0 ≤ a := candidateSetMass_nonneg p A
  have hb0 : 0 ≤ b := candidateSetMass_nonneg p Aᶜ
  have hb1 : b ≤ 1 := candidateSetMass_le_one p Aᶜ
  have hab : a + b = 1 := candidateSetMass_add_compl p A
  have hupper' : epsilon < b := by simpa [A, b] using hupper
  have hbpos : 0 < b := lt_of_le_of_lt hepsilon0 hupper'
  have hepsilonSq : epsilon ^ 2 ≤ epsilon := by
    nlinarith [mul_nonneg hepsilon0 (sub_nonneg.mpr hepsilon1)]
  have hepsilonSqLe : epsilon ^ 2 ≤ epsilon * b := by
    have hprod : 0 ≤ epsilon * (b - epsilon) :=
      mul_nonneg hepsilon0 (sub_nonneg.mpr hupper'.le)
    nlinarith
  have hellCross := ell_mul_lowerMass_le_crossPayoff sigma p x t
  change a * L ≤ cross at hellCross
  have hcrossRaw := representative_crossPayoff_le sigma p (epsilon ^ 2) hp A
  change cross ≤ a * b / 2 + epsilon ^ 2 * a at hcrossRaw
  have hcross : cross ≤ a * b * (1 / 2 + epsilon) := by
    calc
      cross ≤ a * b / 2 + epsilon ^ 2 * a := hcrossRaw
      _ ≤ a * b / 2 + (epsilon * b) * a :=
        add_le_add_right (mul_le_mul_of_nonneg_right hepsilonSqLe ha0) _
      _ = a * b * (1 / 2 + epsilon) := by ring
  have hsplit := setAgainstCandidate_add_compl sigma p A o
  change uA + uB =
    ∑ c : C, Lottery.realMass p c * pairwiseFraction sigma c o at hsplit
  have hreverse := candidateAgainstLottery_add_reverse sigma o p
  obtain ⟨_pMax, _hmax, _hsupport, hpure⟩ := hp
  have htotal : 1 / 2 - epsilon ^ 2 ≤ uA + uB := by
    rw [hsplit]
    linarith [hpure o, hreverse]
  have htriangle := setAgainstCandidate_cut_triangle sigma p A Aᶜ o
  change b * uA ≤ a * uB + cross at htriangle
  have huBtail := upperSetAgainstCandidate_le_mass_mul_tailFraction
    sigma p x o hxo t ht
  change uB ≤ b * r at huBtail
  by_cases ha : a = 0
  · have ho : o ∈ A := by
      change x o ≤ t
      rw [hxo]
      exact ht
    have hLpure := ell_le_candidateAgainstLottery_of_mem sigma p x t o ho
    change L ≤ candidateAgainstLottery sigma o p at hLpure
    have hLhalf : L ≤ 1 / 2 + epsilon ^ 2 := hLpure.trans (hpure o)
    have huAle := setAgainstCandidate_le_mass sigma p A o
    change uA ≤ a at huAle
    have huA0 : uA = 0 := by
      have huA0' := setAgainstCandidate_nonneg sigma p A o
      change 0 ≤ uA at huA0'
      linarith
    have hb : b = 1 := by linarith
    have hrLower : 1 / 2 - epsilon ^ 2 ≤ r := by
      rw [huA0, zero_add] at htotal
      rw [hb, one_mul] at huBtail
      exact htotal.trans huBtail
    constructor
    · nlinarith
    · nlinarith
  · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have hLweighted : L ≤ b * (1 / 2 + epsilon) := by
      have hbase : L ≤ b / 2 + epsilon ^ 2 := by
        apply le_of_mul_le_mul_left _ hapos
        calc
          a * L ≤ cross := hellCross
          _ ≤ a * b / 2 + epsilon ^ 2 * a := hcrossRaw
          _ = a * (b / 2 + epsilon ^ 2) := by ring
      calc
        L ≤ b / 2 + epsilon ^ 2 := hbase
        _ ≤ b / 2 + epsilon * b := add_le_add_right hepsilonSqLe _
        _ = b * (1 / 2 + epsilon) := by ring
    have hfirst : L ≤ 1 / 2 + 2 * epsilon := by
      calc
        L ≤ b * (1 / 2 + epsilon) := hLweighted
        _ ≤ 1 * (1 / 2 + epsilon) :=
          mul_le_mul_of_nonneg_right hb1 (by linarith)
        _ ≤ 1 / 2 + 2 * epsilon := by linarith
    have htriangle' : b * uA ≤ a * uB + a * b * (1 / 2 + epsilon) :=
      htriangle.trans (add_le_add_right hcross _)
    have hkey : b * (1 / 2 - epsilon ^ 2) ≤
        uB + a * b * (1 / 2 + epsilon) := by
      calc
        b * (1 / 2 - epsilon ^ 2) ≤ b * (uA + uB) :=
          mul_le_mul_of_nonneg_left htotal hb0
        _ = b * uA + b * uB := by ring
        _ ≤ (a * uB + a * b * (1 / 2 + epsilon)) + b * uB :=
          add_le_add_left htriangle' _
        _ = uB + a * b * (1 / 2 + epsilon) := by
          rw [show a = 1 - b by linarith]
          ring
    have hpoly : b ^ 2 * (1 / 2 + epsilon) ≤
        uB + b * (epsilon + epsilon ^ 2) := by
      rw [show a = 1 - b by linarith] at hkey
      nlinarith
    have hweightedTail : b * (1 / 2 + epsilon) ≤
        r + epsilon + epsilon ^ 2 := by
      apply le_of_mul_le_mul_left _ hbpos
      calc
        b * (b * (1 / 2 + epsilon)) =
            b ^ 2 * (1 / 2 + epsilon) := by ring
        _ ≤ uB + b * (epsilon + epsilon ^ 2) := hpoly
        _ ≤ b * r + b * (epsilon + epsilon ^ 2) :=
          add_le_add_left huBtail _
        _ = b * (r + epsilon + epsilon ^ 2) := by ring
    constructor
    · exact hfirst
    · calc
        L ≤ b * (1 / 2 + epsilon) := hLweighted
        _ ≤ r + epsilon + epsilon ^ 2 := hweightedTail
        _ ≤ r + 2 * epsilon := by linarith

/-! ## A finite upper-mass quantile -/

/-- Candidates carrying positive lottery mass. -/
def positiveSupportFinset {C : Type v} [Fintype C]
    (p : Lottery C) : Finset C :=
  Finset.univ.filter fun c ↦ 0 < Lottery.realMass p c

theorem positiveSupportFinset_nonempty {C : Type v} [Fintype C]
    (p : Lottery C) : (positiveSupportFinset p).Nonempty := by
  classical
  by_contra hnone
  have hzero : ∀ c : C, Lottery.realMass p c = 0 := by
    intro c
    apply le_antisymm
    · exact le_of_not_gt fun hpos ↦ hnone ⟨c,
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, hpos⟩⟩
    · exact Lottery.realMass_nonneg p c
  have hsum := Lottery.sum_realMass_eq_one p
  simp_rw [hzero] at hsum
  simp at hsum

/-- Above the largest positive-mass coordinate, the strict upper mass is
zero. -/
theorem upperMass_eq_zero_of_positiveSupport_max
    {C : Type v} [Fintype C]
    (p : Lottery C) (x : NormalizedVector C) (cmax : C)
    (hcmax : ∀ c : C, 0 < Lottery.realMass p c → x c ≤ x cmax) :
    candidateSetMass p (lowerLevelSet x (x cmax))ᶜ = 0 := by
  classical
  unfold candidateSetMass
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : 0 < Lottery.realMass p c
  · have hnot : c ∉ (lowerLevelSet x (x cmax))ᶜ := by
      intro hcomp
      exact hcomp (hcmax c hc)
    simp [restrictedWeight, hnot]
  · have hmass : Lottery.realMass p c = 0 :=
      le_antisymm (le_of_not_gt hc) (Lottery.realMass_nonneg p c)
    simp [restrictedWeight, hmass]

/-- A finite weighted distribution has a positive-mass threshold candidate
whose strict upper mass is at most `epsilon`, while all smaller nonnegative
thresholds have strict upper mass greater than `epsilon`. -/
theorem exists_positiveSupport_upperMass_threshold
    {C : Type v} [Fintype C]
    (p : Lottery C) (x : NormalizedVector C) (epsilon : ℝ)
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon < 1) :
    ∃ q : C,
      0 < Lottery.realMass p q ∧
      candidateSetMass p (lowerLevelSet x (x q))ᶜ ≤ epsilon ∧
      ∀ t : ℝ, 0 ≤ t → t < x q →
        epsilon < candidateSetMass p (lowerLevelSet x t)ᶜ := by
  classical
  let S : Finset C := positiveSupportFinset p
  let E : Finset C := S.filter fun c ↦
    candidateSetMass p (lowerLevelSet x (x c))ᶜ ≤ epsilon
  have hS : S.Nonempty := positiveSupportFinset_nonempty p
  obtain ⟨cmax, hcmaxS, hcmaxEq⟩ := Finset.exists_mem_eq_sup' hS x
  have hcmax : ∀ c : C, 0 < Lottery.realMass p c → x c ≤ x cmax := by
    intro c hc
    have hcS : c ∈ S := by simp [S, positiveSupportFinset, hc]
    calc
      x c ≤ S.sup' hS x := Finset.le_sup' x hcS
      _ = x cmax := hcmaxEq
  have hupperMax :
      candidateSetMass p (lowerLevelSet x (x cmax))ᶜ ≤ epsilon := by
    rw [upperMass_eq_zero_of_positiveSupport_max p x cmax hcmax]
    exact hepsilon0
  have hE : E.Nonempty := by
    refine ⟨cmax, ?_⟩
    simp only [E, Finset.mem_filter]
    exact ⟨hcmaxS, hupperMax⟩
  obtain ⟨q, hqE, hqEq⟩ := Finset.exists_mem_eq_inf' hE x
  have hqS : q ∈ S := (Finset.mem_filter.mp hqE).1
  have hqpos : 0 < Lottery.realMass p q := by
    simpa [S, positiveSupportFinset] using hqS
  have hqUpper : candidateSetMass p (lowerLevelSet x (x q))ᶜ ≤ epsilon :=
    (Finset.mem_filter.mp hqE).2
  refine ⟨q, hqpos, hqUpper, ?_⟩
  intro t ht htq
  by_contra hnot
  have htUpper : candidateSetMass p (lowerLevelSet x t)ᶜ ≤ epsilon :=
    le_of_not_gt hnot
  let T : Finset C := S.filter fun c ↦ x c ≤ t
  have hT : T.Nonempty := by
    by_contra hTnone
    have hTzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTnone
    have hmassAll : candidateSetMass p (lowerLevelSet x t)ᶜ = 1 := by
      calc
        candidateSetMass p (lowerLevelSet x t)ᶜ =
            ∑ c : C, Lottery.realMass p c := by
          unfold candidateSetMass
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : 0 < Lottery.realMass p c
          · have hcS : c ∈ S := by simp [S, positiveSupportFinset, hc]
            have hct : t < x c := by
              by_contra hle
              have hcT : c ∈ T := by
                simp [T, hcS, le_of_not_gt hle]
              simp [hTzero] at hcT
            have hcUpper : c ∈ (lowerLevelSet x t)ᶜ := by
              change ¬x c ≤ t
              exact not_le.mpr hct
            simp [restrictedWeight, hcUpper]
          · have hmass : Lottery.realMass p c = 0 :=
              le_antisymm (le_of_not_gt hc) (Lottery.realMass_nonneg p c)
            simp [restrictedWeight, hmass]
        _ = 1 := Lottery.sum_realMass_eq_one p
    linarith
  obtain ⟨c, hcT, hcEq⟩ := Finset.exists_mem_eq_sup' hT x
  have hcS : c ∈ S := (Finset.mem_filter.mp hcT).1
  have hct : x c ≤ t := (Finset.mem_filter.mp hcT).2
  have hsame : candidateSetMass p (lowerLevelSet x (x c))ᶜ =
      candidateSetMass p (lowerLevelSet x t)ᶜ := by
    unfold candidateSetMass
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 < Lottery.realMass p j
    · have hjS : j ∈ S := by simp [S, positiveSupportFinset, hj]
      have hiff : j ∈ (lowerLevelSet x (x c))ᶜ ↔
          j ∈ (lowerLevelSet x t)ᶜ := by
        simp only [Set.mem_compl_iff, mem_lowerLevelSet, not_le]
        change (x c < x j) ↔ (t < x j)
        constructor
        · intro hcj
          by_contra hnotjt
          have hjt : x j ≤ t := le_of_not_gt hnotjt
          have hjT : j ∈ T := by simp [T, hjS, hjt]
          have hjc : x j ≤ x c := by
            calc
              x j ≤ T.sup' hT x := Finset.le_sup' x hjT
              _ = x c := hcEq
          exact (not_lt_of_ge hjc) hcj
        · exact fun htj ↦ hct.trans_lt htj
      unfold restrictedWeight
      by_cases hjlow : j ∈ (lowerLevelSet x (x c))ᶜ
      · rw [if_pos hjlow, if_pos (hiff.mp hjlow)]
      · rw [if_neg hjlow, if_neg (fun h ↦ hjlow (hiff.mpr h))]
    · have hmass : Lottery.realMass p j = 0 :=
        le_antisymm (le_of_not_gt hj) (Lottery.realMass_nonneg p j)
      simp [restrictedWeight, hmass]
  have hcE : c ∈ E := by
    apply Finset.mem_filter.mpr
    refine ⟨hcS, ?_⟩
    rw [hsame]
    exact htUpper
  have hqc : x q ≤ x c := by
    calc
      x q = E.inf' hE x := hqEq.symm
      _ ≤ x c := Finset.inf'_le x hcE
  linarith

/-! ## Support and integral estimates -/

/-- Representative approximate maximality alone gives the global half bound
on the numerator integrand. -/
theorem representative_ell_le_half_add_two_mul
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (o : C) (hxo : x o = 0) (epsilon t : ℝ)
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (ht : 0 ≤ t)
    (hp : IsRepresentativeApproxMaximal sigma (epsilon ^ 2) p) :
    ell sigma p x t ≤ 1 / 2 + 2 * epsilon := by
  have ho : o ∈ lowerLevelSet x t := by
    change x o ≤ t
    rw [hxo]
    exact ht
  have hell := ell_le_candidateAgainstLottery_of_mem sigma p x t o ho
  obtain ⟨_pMax, _hmax, _hsupport, hpure⟩ := hp
  have hepsilonSq : epsilon ^ 2 ≤ epsilon := by
    nlinarith [mul_nonneg hepsilon0 (sub_nonneg.mpr hepsilon1)]
  exact hell.trans (by nlinarith [hpure o])

/-- Averaging the pointwise coordinate/cutoff inequality gives
`x_j ≤ R + A_j`. -/
theorem coordinate_le_denominator_add_candidateCutoffAverage
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (j : C) :
    x j ≤ biasedDenominator sigma x + candidateCutoffAverage sigma x j := by
  have hpoint : ∀ voter : V,
      x j ≤ voterGap sigma x voter + ellCutoff sigma x voter j := by
    intro voter
    have h := coordinate_le_two_voterBase_add_ellCutoff sigma x voter j
    rw [voterBase] at h
    nlinarith
  have havg := finiteAverage_le_of_forall_maximal hpoint
  calc
    x j = finiteAverage (fun _ : V ↦ x j) := by
      unfold finiteAverage
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card V : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
      field_simp
    _ ≤ finiteAverage (fun voter : V ↦
        voterGap sigma x voter + ellCutoff sigma x voter j) := havg
    _ = finiteAverage (voterGap sigma x) +
        finiteAverage (fun voter ↦ ellCutoff sigma x voter j) := by
      unfold finiteAverage
      rw [Finset.sum_add_distrib]
      ring
    _ = biasedDenominator sigma x + candidateCutoffAverage sigma x j := by
      rw [biasedDenominator_eq_finiteAverage_voterGap]
      rfl

/-- Every positive-mass candidate of a representative approximate Maximal
lottery has cutoff average at most four denominator units. -/
theorem representative_support_candidateCutoffAverage_le_four
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (delta : ℝ)
    (hp : IsRepresentativeApproxMaximal sigma delta p)
    (x : NormalizedVector C) (o j : C) (hxo : x o = 0)
    (hj : 0 < Lottery.realMass p j) :
    candidateCutoffAverage sigma x j ≤ 4 * biasedDenominator sigma x := by
  obtain ⟨pMax, hmax, hsupport, _hpure⟩ := hp
  have hjSupport : j ∈ p.support := by
    rw [PMF.mem_support_iff]
    intro hzero
    rw [Lottery.realMass, hzero] at hj
    simp at hj
  have hjMaxSupport : j ∈ pMax.support := hsupport hjSupport
  have hjMaxNe : pMax j ≠ 0 := (PMF.mem_support_iff pMax j).mp hjMaxSupport
  have hjMax : 0 < Lottery.realMass pMax j := by
    rw [Lottery.realMass]
    exact ENNReal.toReal_pos hjMaxNe (pMax.apply_ne_top j)
  have hcost := maximal_support_candidateSocialCost_le_nine
    pMax hmax j hjMax (biasedConsistentPseudoMetric sigma x) o
  rw [candidateSocialCost_biasedConsistentPseudoMetric,
    candidateSocialCost_biasedConsistentPseudoMetric,
    candidateCutoffAverage_eq_zero_of_coordinate_eq_zero sigma x o hxo,
    add_zero] at hcost
  linarith

/-- Positive-mass coordinates of a representative approximate Maximal
lottery are at most five denominator units. -/
theorem representative_support_coordinate_le_five
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (delta : ℝ)
    (hp : IsRepresentativeApproxMaximal sigma delta p)
    (x : NormalizedVector C) (o j : C) (hxo : x o = 0)
    (hj : 0 < Lottery.realMass p j) :
    x j ≤ 5 * biasedDenominator sigma x := by
  have hx := coordinate_le_denominator_add_candidateCutoffAverage sigma x j
  have hcut := representative_support_candidateCutoffAverage_le_four
    sigma p delta hp x o j hxo hj
  linarith

theorem candidateSetMass_upper_eq_sum_filter
    {C : Type v} [Fintype C]
    (p : Lottery C) (x : NormalizedVector C) (t : ℝ) :
    candidateSetMass p (lowerLevelSet x t)ᶜ =
      ∑ j ∈ Finset.univ.filter (fun j : C ↦ t < x j),
        Lottery.realMass p j := by
  classical
  unfold candidateSetMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : t < x j
  · have hmem : j ∈ (lowerLevelSet x t)ᶜ := by
      simp only [Set.mem_compl_iff, mem_lowerLevelSet, not_le]
      exact hj
    simp [restrictedWeight, hj, hmem]
  · have hnotmem : j ∉ (lowerLevelSet x t)ᶜ := by
      intro hmem
      have : t < x j := by
        simpa only [Set.mem_compl_iff, mem_lowerLevelSet, not_le] using hmem
      exact hj this
    simp [restrictedWeight, hj, hnotmem]

/-- The part of the numerator integral above a threshold of upper mass at
most `epsilon` is at most `4 epsilon R`. -/
theorem representative_integral_ell_from_le_four_mul
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (o : C) (hxo : x o = 0) (delta epsilon tau : ℝ)
    (htau : 0 ≤ tau)
    (hp : IsRepresentativeApproxMaximal sigma delta p)
    (hupper : candidateSetMass p (lowerLevelSet x tau)ᶜ ≤ epsilon) :
    (∫ t in Set.Ici tau, ell sigma p x t) ≤
      4 * epsilon * biasedDenominator sigma x := by
  have htail := integral_ell_from_le_mul_upperCoordinateMass
    sigma p x tau (4 * biasedDenominator sigma x) htau
    (fun j hj ↦ representative_support_candidateCutoffAverage_le_four
      sigma p delta hp x o j hxo hj)
  rw [← candidateSetMass_upper_eq_sum_filter p x tau] at htail
  calc
    (∫ t in Set.Ici tau, ell sigma p x t) ≤
        (4 * biasedDenominator sigma x) *
          candidateSetMass p (lowerLevelSet x tau)ᶜ := htail
    _ ≤ (4 * biasedDenominator sigma x) * epsilon :=
      mul_le_mul_of_nonneg_left hupper
        (mul_nonneg (by norm_num) (biasedDenominator_nonnegative sigma x))
    _ = 4 * epsilon * biasedDenominator sigma x := by ring

/-- Splitting every finite cutoff at `tau` splits the public numerator into
its interval and upper-tail integrals. -/
theorem biasedNumerator_eq_integral_zero_to_add_from
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (tau : ℝ) (htau : 0 ≤ tau) :
    biasedNumerator sigma p x =
      (∫ t in (0 : ℝ)..tau, ell sigma p x t) +
        ∫ t in Set.Ici tau, ell sigma p x t := by
  rw [biasedNumerator_eq_finiteThresholdSum,
    integral_ell_zero_to_eq sigma p x tau htau,
    integral_ell_from_eq sigma p x tau htau]
  unfold finiteBiasedNumerator finiteAverage
  rw [← add_div, ← Finset.sum_add_distrib]
  apply congrArg (fun z : ℝ ↦ z / (Fintype.card V : ℝ))
  apply Finset.sum_congr rfl
  intro voter _
  exact (weighted_min_add_tailExcess (Finset.univ : Finset C)
    (Lottery.realMass p) (fun j ↦ ellCutoff sigma x voter j) tau).symm

/-- The normalized numerator bound for representative approximate Maximal
lotteries.  This is the finite version of the `1 + 14 epsilon` estimate in
Cai et al. -/
theorem representative_biasedNumerator_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (o : C) (hxo : x o = 0) (epsilon : ℝ)
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon < 1)
    (hp : IsRepresentativeApproxMaximal sigma (epsilon ^ 2) p) :
    biasedNumerator sigma p x ≤
      (1 + 14 * epsilon) * biasedDenominator sigma x := by
  obtain ⟨q, hqpos, hqUpper, hqBelow⟩ :=
    exists_positiveSupport_upperMass_threshold p x epsilon
      hepsilon0 hepsilon1
  let tau : ℝ := x q
  have htau : 0 ≤ tau := x.nonnegative q
  have hlowPoint : ∀ t : ℝ, 0 ≤ t → t < tau →
      ell sigma p x t ≤ tailFraction sigma x t + 2 * epsilon := by
    intro t ht hlt
    exact (representative_ell_bounds_of_upperMass_gt
      sigma p x o hxo epsilon t hepsilon0 hepsilon1.le ht hp
      (hqBelow t ht hlt)).2
  have hlow := integral_ell_zero_to_le_tail_add
    sigma p x tau epsilon htau hlowPoint
  have htail := representative_integral_ell_from_le_four_mul
    sigma p x o hxo (epsilon ^ 2) epsilon tau htau hp hqUpper
  have htauUpper : tau ≤ 5 * biasedDenominator sigma x :=
    representative_support_coordinate_le_five
      sigma p (epsilon ^ 2) hp x o q hxo hqpos
  have hsplit := biasedNumerator_eq_integral_zero_to_add_from
    sigma p x tau htau
  rw [hsplit]
  calc
    (∫ t in (0 : ℝ)..tau, ell sigma p x t) +
          ∫ t in Set.Ici tau, ell sigma p x t ≤
        (biasedDenominator sigma x + 2 * epsilon * tau) +
          4 * epsilon * biasedDenominator sigma x :=
      add_le_add hlow htail
    _ ≤ (1 + 14 * epsilon) * biasedDenominator sigma x := by
      have hscaled : 0 ≤ epsilon *
          (5 * biasedDenominator sigma x - tau) :=
        mul_nonneg hepsilon0 (sub_nonneg.mpr htauUpper)
      nlinarith

/-! ## Metric-level component bound -/

/-- The `3 + 28 epsilon` social-cost bound for a representative approximate
Maximal lottery in every consistent pseudometric. -/
theorem representativeApproxMaximal_socialCost_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Lottery C) (epsilon : ℝ)
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon < 1)
    (hp : IsRepresentativeApproxMaximal sigma (epsilon ^ 2) p)
    (d : ConsistentPseudoMetric sigma) :
    lotterySocialCost d p ≤
      (3 + 28 * epsilon) * optimalSocialCost d := by
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  by_cases hradiusZero : candidateRadius d o = 0
  · have hcost := lotterySocialCost_eq_reference_of_radius_eq_zero
      d p o hradiusZero
    rw [hcost, ho]
    have hopt := optimalSocialCost_nonneg d
    have hfactor : 1 ≤ 3 + 28 * epsilon := by linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor hopt
  · have hradius : 0 < candidateRadius d o :=
      lt_of_le_of_ne (candidateRadius_nonnegative d o) (Ne.symm hradiusZero)
    let x := normalizedDistanceVector d o hradius
    have hxo : x o = 0 := by simp [x]
    have hnum := representative_biasedNumerator_le
      sigma p x o hxo epsilon hepsilon0 hepsilon1 hp
    have hcostExcess : lotterySocialCost d p - optimalSocialCost d ≤
        candidateRadius d o * biasedNumerator sigma p x := by
      simpa [x, ho] using
        (lotterySocialCost_sub_reference_le_scaled_biasedNumerator
          d p o hradius)
    have hden : candidateRadius d o * biasedDenominator sigma x ≤
        2 * optimalSocialCost d := by
      simpa [x, ho] using
        (radius_mul_biasedDenominator_le_two_candidateSocialCost
          d o hradius)
    have hfactor0 : 0 ≤ 1 + 14 * epsilon := by linarith
    have hscaled : candidateRadius d o * biasedNumerator sigma p x ≤
        (2 + 28 * epsilon) * optimalSocialCost d := by
      calc
        candidateRadius d o * biasedNumerator sigma p x ≤
            candidateRadius d o *
              ((1 + 14 * epsilon) * biasedDenominator sigma x) :=
          mul_le_mul_of_nonneg_left hnum hradius.le
        _ = (1 + 14 * epsilon) *
            (candidateRadius d o * biasedDenominator sigma x) := by ring
        _ ≤ (1 + 14 * epsilon) * (2 * optimalSocialCost d) :=
          mul_le_mul_of_nonneg_left hden hfactor0
        _ = (2 + 28 * epsilon) * optimalSocialCost d := by ring
    have := hcostExcess.trans hscaled
    linarith

/-- Fixed representative-approximation scale used by the bounded-randomness
construction. -/
def boundedMaximalEpsilon : ℝ :=
  boundedRandomnessL ^ 3 / 150000

theorem boundedMaximalEpsilon_pos : 0 < boundedMaximalEpsilon := by
  have hL := boundedRandomnessL_mem
  have hL0 : 0 < boundedRandomnessL := by
    norm_num at hL ⊢
    linarith
  unfold boundedMaximalEpsilon
  exact div_pos (pow_pos hL0 3) (by norm_num)

theorem boundedMaximalEpsilon_nonneg : 0 ≤ boundedMaximalEpsilon :=
  boundedMaximalEpsilon_pos.le

theorem boundedMaximalEpsilon_lt_one : boundedMaximalEpsilon < 1 := by
  have hL := boundedRandomnessL_mem
  have hL0 : 0 ≤ boundedRandomnessL := by
    norm_num at hL ⊢
    linarith
  have hL1 : boundedRandomnessL ≤ 1 := by
    norm_num at hL ⊢
    linarith
  have hcube : boundedRandomnessL ^ 3 ≤ (1 : ℝ) := by
    simpa using pow_le_pow_left₀ hL0 hL1 3
  unfold boundedMaximalEpsilon
  nlinarith

theorem twentyEight_mul_boundedMaximalEpsilon :
    28 * boundedMaximalEpsilon = boundedRandomnessA boundedRandomnessL := by
  unfold boundedMaximalEpsilon boundedRandomnessA
  ring

/-- Fixed universal (hence in particular strongly-consistent) Maximal
component bound. -/
theorem boundedMaximal_strong_cost_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Lottery C)
    (hp : IsRepresentativeApproxMaximal sigma (boundedMaximalEpsilon ^ 2) p)
    (d : ConsistentPseudoMetric sigma) :
    lotterySocialCost d p ≤ strongMaximalBound * optimalSocialCost d := by
  have h := representativeApproxMaximal_socialCost_le
    p boundedMaximalEpsilon boundedMaximalEpsilon_nonneg
      boundedMaximalEpsilon_lt_one hp d
  rw [twentyEight_mul_boundedMaximalEpsilon] at h
  simpa [strongMaximalBound] using h

/-! ## The inconsistent-metric improvement -/

/-- A strict normalized coordinate gap paid by a pairwise majority is a
lower bound on the voter-gap tail fraction. -/
theorem pairwiseFraction_le_tailFraction_of_coordinateGap
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C)
    (a b : C) (t : ℝ) (ht : 0 ≤ t) (hgap : t < x a - x b) :
    pairwiseFraction sigma a b ≤ tailFraction sigma x t := by
  classical
  have hab : a ≠ b := by
    intro h
    subst b
    linarith
  rw [pairwiseFraction, if_neg hab]
  unfold tailFraction finiteAverage
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  apply div_le_div_of_nonneg_right _ hcard.le
  apply Finset.sum_le_sum
  intro voter _
  by_cases hrank : Profile.RanksAbove sigma voter a b
  · have hdiff : 0 ≤ x a - x b := by linarith
    have hpair : t < pairGap sigma x voter (a, b) := by
      simpa [pairGap, hrank, max_eq_left hdiff] using hgap
    have hvoter : t < voterGap sigma x voter :=
      hpair.trans_le (pairGap_le_voterGap sigma x voter a b)
    rw [pairwiseVote, if_pos hrank, if_pos hvoter]
  · rw [pairwiseVote, if_neg hrank]
    split_ifs <;> norm_num

/-- Failure of metric strong consistency supplies a denominator-scaled
threshold with tail probability at least `theta`. -/
theorem not_stronglyConsistent_tailFraction_ge
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (alpha theta : ℝ)
    (halpha : 0 ≤ alpha)
    (hnot : ¬ IsStronglyConsistentMetric d alpha theta)
    (o : C) (ho : candidateSocialCost d o = optimalSocialCost d) :
    ∃ hradius : 0 < candidateRadius d o,
      theta ≤ tailFraction sigma (normalizedDistanceVector d o hradius)
        (alpha * biasedDenominator sigma
          (normalizedDistanceVector d o hradius)) := by
  classical
  have hwitness : ∃ a b : C,
      theta ≤ pairwiseFraction sigma a b ∧
        2 * alpha * candidateSocialCost d o <
          d.candidateDistance o a - d.candidateDistance o b := by
    by_contra hnone
    push Not at hnone
    apply hnot
    refine ⟨o, ho, ?_⟩
    intro a b hab
    exact hnone a b hab
  obtain ⟨a, b, habVote, habDistance⟩ := hwitness
  have hradius : 0 < candidateRadius d o := by
    by_contra hnotpos
    have hradiusZero : candidateRadius d o = 0 :=
      le_antisymm (le_of_not_gt hnotpos) (candidateRadius_nonnegative d o)
    have haZero : d.candidateDistance o a = 0 := by
      apply le_antisymm
      · exact (candidateDistance_le_radius d o a).trans_eq hradiusZero
      · exact d.candidateDistance_nonneg o a
    have hbZero : d.candidateDistance o b = 0 := by
      apply le_antisymm
      · exact (candidateDistance_le_radius d o b).trans_eq hradiusZero
      · exact d.candidateDistance_nonneg o b
    rw [haZero, hbZero, sub_zero] at habDistance
    have hnonneg : 0 ≤ 2 * alpha * candidateSocialCost d o :=
      mul_nonneg (mul_nonneg (by norm_num) halpha)
        (candidateSocialCost_nonneg d o)
    linarith
  let x := normalizedDistanceVector d o hradius
  let R := biasedDenominator sigma x
  have hden : candidateRadius d o * R ≤
      2 * candidateSocialCost d o := by
    simpa [x, R] using
      (radius_mul_biasedDenominator_le_two_candidateSocialCost
        d o hradius)
  have hscaledDen : alpha * (candidateRadius d o * R) ≤
      alpha * (2 * candidateSocialCost d o) :=
    mul_le_mul_of_nonneg_left hden halpha
  have hscale : candidateRadius d o * (x a - x b) =
      d.candidateDistance o a - d.candidateDistance o b := by
    simp only [x, normalizedDistanceVector_apply]
    field_simp [hradius.ne']
  have hscaledGap : candidateRadius d o * (alpha * R) <
      candidateRadius d o * (x a - x b) := by
    rw [hscale]
    nlinarith
  have hgap : alpha * R < x a - x b :=
    lt_of_mul_lt_mul_left hscaledGap hradius.le
  have ht : 0 ≤ alpha * R :=
    mul_nonneg halpha (biasedDenominator_nonnegative sigma x)
  refine ⟨hradius, habVote.trans ?_⟩
  exact pairwiseFraction_le_tailFraction_of_coordinateGap
    sigma x a b (alpha * R) ht hgap

/-- A high voter-gap tail at `alpha R` removes the rectangular
`alpha beta R` contribution from the normalized numerator bound. -/
theorem representative_biasedNumerator_le_of_tail
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (o : C) (hxo : x o = 0) (epsilon alpha beta : ℝ)
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon < 1)
    (halpha0 : 0 ≤ alpha) (halpha5 : alpha ≤ 5)
    (hp : IsRepresentativeApproxMaximal sigma (epsilon ^ 2) p)
    (htailWitness : 1 / 2 + beta ≤
      tailFraction sigma x (alpha * biasedDenominator sigma x)) :
    biasedNumerator sigma p x ≤
      (1 + 14 * epsilon - alpha * beta) *
        biasedDenominator sigma x := by
  obtain ⟨q, hqpos, hqUpper, hqBelow⟩ :=
    exists_positiveSupport_upperMass_threshold p x epsilon
      hepsilon0 hepsilon1
  let R : ℝ := biasedDenominator sigma x
  let tau : ℝ := x q
  let rho : ℝ := alpha * R
  have hR0 : 0 ≤ R := biasedDenominator_nonnegative sigma x
  have htau : 0 ≤ tau := x.nonnegative q
  have hrho : 0 ≤ rho := mul_nonneg halpha0 hR0
  have hnormal : ∀ t : ℝ, 0 ≤ t → t < tau →
      ell sigma p x t ≤ tailFraction sigma x t + 2 * epsilon := by
    intro t ht hlt
    exact (representative_ell_bounds_of_upperMass_gt
      sigma p x o hxo epsilon t hepsilon0 hepsilon1.le ht hp
      (hqBelow t ht hlt)).2
  have himproved : ∀ t : ℝ, 0 ≤ t → t < rho →
      ell sigma p x t ≤ tailFraction sigma x t + 2 * epsilon - beta := by
    intro t ht htrho
    have hellHalf := representative_ell_le_half_add_two_mul
      sigma p x o hxo epsilon t hepsilon0 hepsilon1.le ht hp
    have htailMono : tailFraction sigma x rho ≤ tailFraction sigma x t :=
      tailFraction_antitone sigma x htrho.le
    have hwitness : 1 / 2 + beta ≤ tailFraction sigma x rho := by
      simpa [rho, R] using htailWitness
    linarith
  have htail := representative_integral_ell_from_le_four_mul
    sigma p x o hxo (epsilon ^ 2) epsilon tau htau hp hqUpper
  have htauUpper : tau ≤ 5 * R := by
    simpa [tau, R] using
      (representative_support_coordinate_le_five
        sigma p (epsilon ^ 2) hp x o q hxo hqpos)
  have hsplit := biasedNumerator_eq_integral_zero_to_add_from
    sigma p x tau htau
  rw [hsplit]
  by_cases hcase : rho ≤ tau
  · have hlow := integral_ell_zero_to_le_tail_add_sub_rectangle
      sigma p x tau rho epsilon beta htau hrho hcase hnormal himproved
    calc
      (∫ t in (0 : ℝ)..tau, ell sigma p x t) +
            ∫ t in Set.Ici tau, ell sigma p x t ≤
          (R + 2 * epsilon * tau - beta * rho) +
            4 * epsilon * R := add_le_add hlow htail
      _ ≤ (1 + 14 * epsilon - alpha * beta) * R := by
        have hscaled : 0 ≤ epsilon * (5 * R - tau) :=
          mul_nonneg hepsilon0 (sub_nonneg.mpr htauUpper)
        dsimp [rho]
        nlinarith
  · have htauRho : tau ≤ rho := (not_le.mp hcase).le
    have hlowRho := integral_ell_zero_to_le_tail_add
      sigma p x rho (epsilon - beta / 2) hrho (by
        intro t ht htrho
        have h := himproved t ht htrho
        nlinarith)
    have hint : IntervalIntegrable (ell sigma p x) volume 0 rho := by
      rw [intervalIntegrable_iff, uIoc_of_le hrho]
      exact (integrableOn_ell_Ici sigma p x).mono_set fun t ht ↦ ht.1.le
    have hae : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc (0 : ℝ) rho))]
        ell sigma p x :=
      Filter.Eventually.of_forall fun t ↦ ell_nonnegative sigma p x t
    have hlowMono : (∫ t in (0 : ℝ)..tau, ell sigma p x t) ≤
        ∫ t in (0 : ℝ)..rho, ell sigma p x t :=
      intervalIntegral.integral_mono_interval le_rfl htau htauRho hae hint
    calc
      (∫ t in (0 : ℝ)..tau, ell sigma p x t) +
            ∫ t in Set.Ici tau, ell sigma p x t ≤
          (∫ t in (0 : ℝ)..rho, ell sigma p x t) +
            ∫ t in Set.Ici tau, ell sigma p x t :=
        add_le_add_left hlowMono _
      _ ≤ (R + 2 * (epsilon - beta / 2) * rho) +
            4 * epsilon * R := add_le_add hlowRho htail
      _ ≤ (1 + 14 * epsilon - alpha * beta) * R := by
        have hscaled : 0 ≤
            2 * epsilon * (5 - alpha) * R :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) hepsilon0)
              (sub_nonneg.mpr halpha5)) hR0
        dsimp [rho]
        nlinarith

/-- Metric-level improvement when strong consistency fails. -/
theorem representativeApproxMaximal_inconsistent_socialCost_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Lottery C) (epsilon alpha beta : ℝ)
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon < 1)
    (halpha0 : 0 ≤ alpha) (halpha5 : alpha ≤ 5)
    (hfactor0 : 0 ≤ 1 + 14 * epsilon - alpha * beta)
    (hp : IsRepresentativeApproxMaximal sigma (epsilon ^ 2) p)
    (d : ConsistentPseudoMetric sigma)
    (hnot : ¬ IsStronglyConsistentMetric d alpha (1 / 2 + beta)) :
    lotterySocialCost d p ≤
      (3 + 28 * epsilon - 2 * alpha * beta) * optimalSocialCost d := by
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  obtain ⟨hradius, htail⟩ := not_stronglyConsistent_tailFraction_ge
    d alpha (1 / 2 + beta) halpha0 hnot o ho
  let x := normalizedDistanceVector d o hradius
  have hxo : x o = 0 := by simp [x]
  have hnum := representative_biasedNumerator_le_of_tail
    sigma p x o hxo epsilon alpha beta hepsilon0 hepsilon1
      halpha0 halpha5 hp (by simpa [x] using htail)
  have hcostExcess : lotterySocialCost d p - optimalSocialCost d ≤
      candidateRadius d o * biasedNumerator sigma p x := by
    simpa [x, ho] using
      (lotterySocialCost_sub_reference_le_scaled_biasedNumerator
        d p o hradius)
  have hden : candidateRadius d o * biasedDenominator sigma x ≤
      2 * optimalSocialCost d := by
    simpa [x, ho] using
      (radius_mul_biasedDenominator_le_two_candidateSocialCost
        d o hradius)
  have hscaled : candidateRadius d o * biasedNumerator sigma p x ≤
      (2 + 28 * epsilon - 2 * alpha * beta) * optimalSocialCost d := by
    calc
      candidateRadius d o * biasedNumerator sigma p x ≤
          candidateRadius d o *
            ((1 + 14 * epsilon - alpha * beta) *
              biasedDenominator sigma x) :=
        mul_le_mul_of_nonneg_left hnum hradius.le
      _ = (1 + 14 * epsilon - alpha * beta) *
          (candidateRadius d o * biasedDenominator sigma x) := by ring
      _ ≤ (1 + 14 * epsilon - alpha * beta) *
          (2 * optimalSocialCost d) :=
        mul_le_mul_of_nonneg_left hden hfactor0
      _ = (2 + 28 * epsilon - 2 * alpha * beta) *
          optimalSocialCost d := by ring
  have := hcostExcess.trans hscaled
  linarith

theorem boundedMaximal_refinedFactor_nonneg :
    0 ≤ 1 + 14 * boundedMaximalEpsilon -
      boundedStableAlpha * (boundedRandomnessL / 9) := by
  have hL := boundedRandomnessL_mem
  have hL0 : 0 ≤ boundedRandomnessL := by
    norm_num at hL ⊢
    linarith
  have hL1 : boundedRandomnessL ≤ 1 := by
    norm_num at hL ⊢
    linarith
  have hLsq : boundedRandomnessL ^ 2 ≤ (1 : ℝ) := by
    simpa using pow_le_pow_left₀ hL0 hL1 2
  have hcube : 0 ≤ boundedRandomnessL ^ 3 := pow_nonneg hL0 3
  unfold boundedMaximalEpsilon boundedStableAlpha
  nlinarith

theorem boundedStableAlpha_le_five : boundedStableAlpha ≤ 5 := by
  have hL := boundedRandomnessL_mem
  unfold boundedStableAlpha
  norm_num at hL ⊢
  linarith

theorem boundedMaximal_inconsistent_factor :
    3 + 28 * boundedMaximalEpsilon -
        2 * boundedStableAlpha * (boundedRandomnessL / 9) =
      inconsistentMaximalBound := by
  unfold boundedMaximalEpsilon boundedStableAlpha inconsistentMaximalBound
    boundedRandomnessA boundedRandomnessB
  ring

/-- Fixed inconsistent-regime Maximal component bound. -/
theorem boundedMaximal_inconsistent_cost_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Lottery C)
    (hp : IsRepresentativeApproxMaximal sigma (boundedMaximalEpsilon ^ 2) p)
    (d : ConsistentPseudoMetric sigma)
    (hnot : ¬ IsStronglyConsistentMetric d boundedStableAlpha
      boundedStableTheta) :
    lotterySocialCost d p ≤
      inconsistentMaximalBound * optimalSocialCost d := by
  have h := representativeApproxMaximal_inconsistent_socialCost_le
    p boundedMaximalEpsilon boundedStableAlpha (boundedRandomnessL / 9)
      boundedMaximalEpsilon_nonneg boundedMaximalEpsilon_lt_one
      boundedStableAlpha_nonneg boundedStableAlpha_le_five
      boundedMaximal_refinedFactor_nonneg hp d (by
        simpa [boundedStableTheta] using hnot)
  rw [boundedMaximal_inconsistent_factor] at h
  exact h

/-! ## A fixed finite uniform list -/

/-- Monotonicity in the additive representative-approximation error. -/
theorem IsRepresentativeApproxMaximal.mono
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    {sigma : Profile V C} {p : Lottery C} {delta delta' : ℝ}
    (hp : IsRepresentativeApproxMaximal sigma delta p)
    (hdelta : delta ≤ delta') :
    IsRepresentativeApproxMaximal sigma delta' p := by
  obtain ⟨pMax, hmax, hsupport, hpure⟩ := hp
  exact ⟨pMax, hmax, hsupport, fun a ↦ (hpure a).trans (by linarith)⟩

/-- A concrete sample size large enough to make the empirical representative
error at most `boundedMaximalEpsilon²`. -/
def boundedMaximalSampleSize : Nat :=
  28 * 150000 ^ 2 * 11 ^ 6

theorem boundedMaximalSampleSize_pos : 0 < boundedMaximalSampleSize := by
  unfold boundedMaximalSampleSize
  positivity

/-- Public fixed length of the uniform Maximal component list. -/
def boundedMaximalListLength : Nat := boundedMaximalSampleSize ^ 4

theorem boundedMaximalListLength_pos : 0 < boundedMaximalListLength := by
  unfold boundedMaximalListLength
  exact Nat.pow_pos boundedMaximalSampleSize_pos

theorem boundedMaximal_empirical_error_le :
    28 / (boundedMaximalSampleSize : ℝ) ≤ boundedMaximalEpsilon ^ 2 := by
  have hL := boundedRandomnessL_mem
  have hL11 : (1 : ℝ) / 11 ≤ boundedRandomnessL := by
    norm_num at hL ⊢
    linarith
  have hpow := pow_le_pow_left₀
    (by norm_num : (0 : ℝ) ≤ 1 / 11) hL11 6
  unfold boundedMaximalSampleSize boundedMaximalEpsilon
  norm_num at hpow ⊢
  nlinarith

/-- One fixed-length uniform list simultaneously supplies both Maximal
component bounds needed by the final mixture. -/
theorem exists_boundedMaximalList
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    ∃ L : KList boundedMaximalListLength C,
      (∀ d : ConsistentPseudoMetric sigma,
        IsStronglyConsistentMetric d boundedStableAlpha boundedStableTheta →
          lotterySocialCost d (L.toLottery boundedMaximalListLength_pos) ≤
            strongMaximalBound * optimalSocialCost d) ∧
      (∀ d : ConsistentPseudoMetric sigma,
        ¬ IsStronglyConsistentMetric d boundedStableAlpha boundedStableTheta →
          lotterySocialCost d (L.toLottery boundedMaximalListLength_pos) ≤
            inconsistentMaximalBound * optimalSocialCost d) := by
  obtain ⟨L, hrep0⟩ := exists_empiricalRepresentativeApproxMaximal
    boundedMaximalSampleSize boundedMaximalSampleSize_pos sigma
  have hrep0' : IsRepresentativeApproxMaximal sigma
      (28 / (boundedMaximalSampleSize : ℝ))
      (L.toLottery boundedMaximalListLength_pos) := by
    simpa [boundedMaximalListLength] using hrep0
  have hrep : IsRepresentativeApproxMaximal sigma
      (boundedMaximalEpsilon ^ 2)
      (L.toLottery boundedMaximalListLength_pos) :=
    hrep0'.mono boundedMaximal_empirical_error_le
  refine ⟨L, ?_, ?_⟩
  · intro d _hstrong
    exact boundedMaximal_strong_cost_le
      (L.toLottery boundedMaximalListLength_pos) hrep d
  · intro d hnot
    exact boundedMaximal_inconsistent_cost_le
      (L.toLottery boundedMaximalListLength_pos) hrep d hnot

end

end MetricVoting.Upstream


