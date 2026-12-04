-- Prove2me | Definitions.hex_b4.hex_96.Def_MetricVoting_Upstream_RepresentativeApproximation
-- name    : MetricVoting_Upstream_RepresentativeApproximation
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:55:31.590617+00:00
-- url     : https://prove2.me/theorems/b4961f62-218e-5d52-acd6-06745d979d72
-- title:
--   From ordinal-CDF approximation to representative maximal lotteries
-- statement:
--   The Condorcet payoff of one candidate at one voter is the mass strictly below
--   that candidate plus half of its atom.  Hence two ordinal CDFs that differ by
--   at most `delta` at every threshold have candidate-payoff difference at most
--   `2 * delta`.  Averaging this pointwise fact gives the representative Maximal
--   lottery interface used by the bounded-randomness construction.

import Definitions.hex_ff.hex_dc.Def_MetricVoting_Upstream_EmpiricalThreshold
import Definitions.hex_52.hex_cd.Def_MetricVoting_Upstream_FiniteGame
import Definitions.hex_e8.hex_90.Def_MetricVoting_Upstream_MaximalExistence
import Mathlib.Order.Interval.Finset.SuccPred

/-!
# From ordinal-CDF approximation to representative maximal lotteries

The Condorcet payoff of one candidate at one voter is the mass strictly below
that candidate plus half of its atom.  Hence two ordinal CDFs that differ by
at most `delta` at every threshold have candidate-payoff difference at most
`2 * delta`.  Averaging this pointwise fact gives the representative Maximal
lottery interface used by the bounded-randomness construction.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- One voter's tie-broken payoff of candidate `a` against lottery `p`. -/
def voterCandidatePayoff {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C) (p : Lottery C) : Real :=
  by
    classical
    exact Lottery.expectation p fun b =>
      if b = a then 1 / 2
      else if Profile.RanksAbove sigma voter a b then 1 else 0

/-- At one voter, payoff is one minus the weak prefix mass plus half the atom. -/
theorem voterCandidatePayoff_eq
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C) (p : Lottery C) :
    voterCandidatePayoff sigma voter a p =
      1 - prefixMass sigma voter p a + Lottery.realMass p a / 2 := by
  classical
  have hpoint (b : C) :
      (if b = a then (1 / 2 : Real)
        else if Profile.RanksAbove sigma voter a b then 1 else 0) =
        1 - prefixIndicator sigma voter a b +
          (if b = a then 1 / 2 else 0) := by
    letI : LinearOrder C := sigma voter
    by_cases hba : b = a
    · subst b
      simp [prefixIndicator]
    · by_cases hab : Profile.RanksAbove sigma voter a b
      · have hnba : ¬ Profile.RanksAbove sigma voter b a := by
          exact Preference.ranksAbove_asymm (sigma voter) hab
        simp [hba, hab, prefixIndicator, hnba]
      · have hbaAbove : Profile.RanksAbove sigma voter b a := by
          have hle : b ≤ a := by
            exact le_of_not_gt hab
          exact lt_of_le_of_ne hle hba
        simp [hba, hab, prefixIndicator, hbaAbove]
  unfold voterCandidatePayoff Lottery.expectation
  change (∑ b : C, Lottery.realMass p b *
      (if b = a then (1 / 2 : Real)
        else if Profile.RanksAbove sigma voter a b then 1 else 0)) = _
  simp_rw [hpoint]
  simp_rw [mul_add, mul_sub]
  simp_rw [mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Lottery.sum_realMass_eq_one]
  rw [show ∑ b : C, Lottery.realMass p b *
        prefixIndicator sigma voter a b = prefixMass sigma voter p a by
    exact (prefixMass_eq_expectation_prefixIndicator sigma voter p a).symm]
  rw [show ∑ b : C, Lottery.realMass p b *
        (if b = a then (1 / 2 : Real) else 0) =
      Lottery.realMass p a / 2 by
    rw [Finset.sum_eq_single a]
    · simp [div_eq_mul_inv]
    · intro b _hb hba
      simp [hba]
    · simp]

/-- A point mass is the difference between two consecutive weak prefixes;
at a minimum element it is the first weak prefix itself. -/
theorem abs_realMass_sub_le_two_thresholdDiscrepancy
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) (p q : Lottery C) (a : C) :
    |Lottery.realMass p a - Lottery.realMass q a| ≤
      2 * thresholdDiscrepancy sigma voter p q := by
  classical
  letI : LinearOrder C := sigma voter
  have hprefix (c : C) :
      |prefixMass sigma voter p c - prefixMass sigma voter q c| ≤
        thresholdDiscrepancy sigma voter p q :=
    Finset.le_sup' (f := prefixDiscrepancy sigma voter p q)
      (Finset.mem_univ c)
  by_cases ha : IsMin a
  · have hminPrefix (r : Lottery C) :
        prefixMass sigma voter r a = Lottery.realMass r a := by
      unfold prefixMass Lottery.eventProbability Profile.RanksAbove
        Preference.ranksAbove
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _hx hxa
        have hnlt : ¬ x < a := ha.not_lt
        simp [hxa, hnlt]
      · simp
    have hfirst := hprefix a
    rw [hminPrefix p, hminPrefix q] at hfirst
    calc
      |Lottery.realMass p a - Lottery.realMass q a| ≤
          thresholdDiscrepancy sigma voter p q := hfirst
      _ ≤ 2 * thresholdDiscrepancy sigma voter p q := by
        nlinarith [thresholdDiscrepancy_nonneg sigma voter p q]
  · letI : LocallyFiniteOrder C := Fintype.toLocallyFiniteOrder
    letI : PredOrder C := LinearLocallyFiniteOrder.predOrder C
    let d : C := Order.pred a
    have hpred (x : C) :
        (x = d ∨ x < d) ↔ x < a := by
      have hmem := Set.ext_iff.mp
        (Set.Iic_pred_eq_Iio_of_not_isMin ha) x
      simpa [d, le_iff_lt_or_eq, or_comm] using hmem
    have hprefixAdd (r : Lottery C) :
        prefixMass sigma voter r a =
          Lottery.realMass r a + prefixMass sigma voter r d := by
      unfold prefixMass Lottery.eventProbability Profile.RanksAbove
        Preference.ranksAbove
      rw [← show (∑ x : C, if x = a then Lottery.realMass r x else 0) =
          Lottery.realMass r a by simp]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _hx
      by_cases hxa : x = a
      · subst x
        have hnotd : ¬(a = d ∨ a < d) := by
          rw [hpred]
          exact lt_irrefl a
        simp [hnotd]
      · by_cases hlt : x < a
        · have hdmem : x = d ∨ x < d := (hpred x).2 hlt
          simp [hxa, hlt, hdmem]
        · have hdmem : ¬(x = d ∨ x < d) := by
            exact fun hx => hlt ((hpred x).1 hx)
          simp [hxa, hlt, hdmem]
    have hp_atom : Lottery.realMass p a =
        prefixMass sigma voter p a - prefixMass sigma voter p d := by
      rw [hprefixAdd p]
      ring
    have hq_atom : Lottery.realMass q a =
        prefixMass sigma voter q a - prefixMass sigma voter q d := by
      rw [hprefixAdd q]
      ring
    rw [hp_atom, hq_atom]
    calc
      |(prefixMass sigma voter p a - prefixMass sigma voter p d) -
          (prefixMass sigma voter q a -
            prefixMass sigma voter q d)| =
        |(prefixMass sigma voter p a - prefixMass sigma voter q a) -
          (prefixMass sigma voter p d -
            prefixMass sigma voter q d)| := by
          congr 1
          ring
      _ ≤
          |prefixMass sigma voter p a - prefixMass sigma voter q a| +
            |prefixMass sigma voter p d -
              prefixMass sigma voter q d| := by
        exact abs_sub _ _
      _ ≤ thresholdDiscrepancy sigma voter p q +
          thresholdDiscrepancy sigma voter p q := add_le_add (hprefix a) (hprefix d)
      _ = 2 * thresholdDiscrepancy sigma voter p q := by ring

/-- Ordinal-CDF discrepancy controls one-voter candidate payoff. -/
theorem voterCandidatePayoff_sub_le_two_thresholdDiscrepancy
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) (a : C) (p q : Lottery C) :
    voterCandidatePayoff sigma voter a p -
        voterCandidatePayoff sigma voter a q ≤
      2 * thresholdDiscrepancy sigma voter p q := by
  rw [voterCandidatePayoff_eq, voterCandidatePayoff_eq]
  have hpref :
      prefixMass sigma voter q a - prefixMass sigma voter p a ≤
        thresholdDiscrepancy sigma voter p q := by
    have habs :
        |prefixMass sigma voter p a - prefixMass sigma voter q a| ≤
          thresholdDiscrepancy sigma voter p q := by
      exact Finset.le_sup'
        (f := prefixDiscrepancy sigma voter p q) (Finset.mem_univ a)
    exact (le_abs_self _).trans (by
      simpa [prefixDiscrepancy, abs_sub_comm] using habs)
  have hatom :
      Lottery.realMass p a - Lottery.realMass q a ≤
        2 * thresholdDiscrepancy sigma voter p q :=
    (le_abs_self _).trans
      (abs_realMass_sub_le_two_thresholdDiscrepancy sigma voter p q a)
  linarith

/-- Condorcet payoff is the voter average of the one-voter payoff. -/
theorem candidateAgainstLottery_eq_finiteAverage_voterCandidatePayoff
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (a : C) (p : Lottery C) :
    candidateAgainstLottery sigma a p =
      finiteAverage fun voter => voterCandidatePayoff sigma voter a p := by
  classical
  let f : V → C → Real := fun voter b =>
    if b = a then 1 / 2
    else if Profile.RanksAbove sigma voter a b then 1 else 0
  have hpair (b : C) :
      pairwiseFraction sigma a b =
        (∑ voter : V, f voter b) / (Fintype.card V : Real) := by
    by_cases hab : a = b
    · subst b
      simp [f, pairwiseFraction, Fintype.card_ne_zero]
    · have hba : b ≠ a := fun h => hab h.symm
      simp [f, pairwiseFraction, pairwiseVote, hab, hba, finiteAverage]
  unfold candidateAgainstLottery voterCandidatePayoff Lottery.expectation
    finiteAverage
  simp_rw [hpair]
  change (∑ b : C, Lottery.realMass p b *
      ((∑ voter : V, f voter b) / (Fintype.card V : Real))) =
    (∑ voter : V, ∑ b : C, Lottery.realMass p b * f voter b) /
      (Fintype.card V : Real)
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Average ordinal-CDF discrepancy controls every Condorcet payoff. -/
theorem candidateAgainstLottery_sub_le_two_averageThresholdDiscrepancy
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (a : C) (p q : Lottery C) :
    candidateAgainstLottery sigma a p - candidateAgainstLottery sigma a q ≤
      2 * averageThresholdDiscrepancy sigma p q := by
  rw [candidateAgainstLottery_eq_finiteAverage_voterCandidatePayoff,
    candidateAgainstLottery_eq_finiteAverage_voterCandidatePayoff]
  unfold averageThresholdDiscrepancy finiteAverage
  have hn : (0 : Real) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  rw [← sub_div, ← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right hn).2
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro voter _hv
  exact voterCandidatePayoff_sub_le_two_thresholdDiscrepancy
    sigma voter a p q

/-- A support-preserving ordinal-CDF approximation of a maximal lottery is a
representative approximate maximal lottery. -/
theorem representativeApproxMaximal_of_averageThresholdDiscrepancy
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (pMax p : Lottery C)
    (hmax : IsMaximalLottery sigma pMax)
    (hsupport : p.support ⊆ pMax.support) (delta : Real)
    (hdelta : averageThresholdDiscrepancy sigma p pMax ≤ delta) :
    IsRepresentativeApproxMaximal sigma (2 * delta) p := by
  classical
  refine ⟨pMax, hmax, hsupport, ?_⟩
  intro a
  have hreverse := condorcetPayoff_add_reverse sigma pMax (PMF.pure a)
  have hmaxPure := hmax (PMF.pure a)
  rw [condorcetPayoff_pure_left] at hreverse
  have hpMax : candidateAgainstLottery sigma a pMax ≤ 1 / 2 := by
    linarith
  have happrox :=
    candidateAgainstLottery_sub_le_two_averageThresholdDiscrepancy
      sigma a p pMax
  linarith

/-- Support of the uniform lottery is contained in any set containing all list
entries. -/
theorem toLottery_support_subset_of_range_subset
    {C : Type v} {K : Nat} (L : KList K C) (hK : 0 < K)
    (p : Lottery C) (hrange : Set.range L ⊆ p.support) :
    (L.toLottery hK).support ⊆ p.support := by
  intro c hc
  have hexists : ∃ i : Fin K, L i = c := by
    simpa [KList.toLottery] using hc
  obtain ⟨i, hi⟩ := hexists
  exact hrange ⟨i, hi⟩

/-- A dimension-free empirical list represents an exact maximal lottery. -/
theorem exists_empiricalRepresentativeApproxMaximal
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (N : Nat) (hN : 0 < N) (sigma : Profile V C) :
    ∃ L : KList (N ^ 4) C,
      IsRepresentativeApproxMaximal sigma (28 / (N : Real))
        (L.toLottery (Nat.pow_pos hN)) := by
  obtain ⟨pMax, hmax⟩ := exists_maximalLottery sigma
  obtain ⟨L, hrange, hdelta⟩ :=
    exists_empiricalList_averageThresholdDiscrepancy N hN sigma pMax
  refine ⟨L, ?_⟩
  have hrep := representativeApproxMaximal_of_averageThresholdDiscrepancy
    sigma pMax (L.toLottery (Nat.pow_pos hN)) hmax
      (toLottery_support_subset_of_range_subset
        L (Nat.pow_pos hN) pMax hrange)
      (14 / (N : Real)) hdelta
  convert hrep using 1 <;> ring

end

end MetricVoting.Upstream


