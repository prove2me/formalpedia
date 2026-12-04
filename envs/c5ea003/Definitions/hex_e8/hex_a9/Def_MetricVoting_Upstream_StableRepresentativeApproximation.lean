-- Prove2me | Definitions.hex_e8.hex_a9.Def_MetricVoting_Upstream_StableRepresentativeApproximation
-- name    : MetricVoting_Upstream_StableRepresentativeApproximation
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:03:25.375974+00:00
-- url     : https://prove2.me/theorems/e8a9c647-a208-511f-bf31-d59bf9f06350
-- title:
--   Empirical representative Stable lotteries
-- statement:
--   Tie breaking is represented by one auxiliary variable in `[0,1]`.  This turns
--   the attack probability into the integral of a `k`th power of an ordinal-CDF
--   segment, so the empirical threshold estimate controls all attacking
--   candidates simultaneously.

import Definitions.hex_57.hex_22.Def_MetricVoting_Upstream_StableExistence
import Definitions.hex_b4.hex_96.Def_MetricVoting_Upstream_RepresentativeApproximation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Empirical representative Stable lotteries

Tie breaking is represented by one auxiliary variable in `[0,1]`.  This turns
the attack probability into the integral of a `k`th power of an ordinal-CDF
segment, so the empirical threshold estimate controls all attacking
candidates simultaneously.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal Interval

noncomputable section

universe u v

/-- The corresponding point of the interval assigned to candidate `a`. -/
def stableSegmentPoint {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C)
    (p : Lottery C) (s : Real) : Real :=
  1 - prefixMass sigma voter p a + s * Lottery.realMass p a

/-- A candidate's atom is contained in its weak ordinal prefix. -/
theorem realMass_le_prefixMass
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (p : Lottery C) (a : C) :
    Lottery.realMass p a ≤ prefixMass sigma voter p a := by
  classical
  unfold prefixMass Lottery.eventProbability
  calc
    Lottery.realMass p a =
        {x : C | x = a ∨ Profile.RanksAbove sigma voter x a}.indicator
          (Lottery.realMass p) a := by simp
    _ ≤ ∑ x : C,
        {x : C | x = a ∨ Profile.RanksAbove sigma voter x a}.indicator
          (Lottery.realMass p) x := by
      exact Finset.single_le_sum
        (fun x _hx ↦ by
          by_cases hx : x ∈ {x : C | x = a ∨
              Profile.RanksAbove sigma voter x a}
          · simp [Set.indicator_of_mem hx, Lottery.realMass_nonneg p x]
          · simp [Set.indicator_of_notMem hx])
        (Finset.mem_univ a)

/-- The real-mass specialization of `stableRankMass` is the affine CDF
segment. -/
theorem stableRankMass_realMass_eq
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C)
    (p : Lottery C) (s : Real) :
    stableRankMass sigma voter a (Lottery.realMass p) s =
      stableSegmentPoint sigma voter a p s := by
  classical
  have hpoint (b : C) :
      stableRankFactor sigma voter a b s =
        1 - prefixIndicator sigma voter a b +
          (if b = a then s else 0) := by
    letI : LinearOrder C := sigma voter
    by_cases hba : b = a
    · subst b
      simp [stableRankFactor, prefixIndicator]
    · by_cases hab : Profile.RanksAbove sigma voter a b
      · have hnba : ¬Profile.RanksAbove sigma voter b a :=
          Preference.ranksAbove_asymm (sigma voter) hab
        simp [stableRankFactor, prefixIndicator, hba, hab, hnba]
      · have hbaAbove : Profile.RanksAbove sigma voter b a := by
          have hle : b ≤ a := le_of_not_gt hab
          exact lt_of_le_of_ne hle hba
        simp [stableRankFactor, prefixIndicator, hba, hab, hbaAbove]
  unfold stableRankMass stableSegmentPoint
  simp_rw [hpoint, mul_add, mul_sub, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Lottery.sum_realMass_eq_one]
  rw [show ∑ b : C, Lottery.realMass p b *
        prefixIndicator sigma voter a b = prefixMass sigma voter p a by
    exact (prefixMass_eq_expectation_prefixIndicator sigma voter p a).symm]
  rw [show ∑ b : C, Lottery.realMass p b *
        (if b = a then s else 0) = s * Lottery.realMass p a by
    rw [Finset.sum_eq_single a]
    · simp
      ring
    · intro b _hb hba
      simp [hba]
    · simp]

/-- Stable attack is the integral of the `k`th power along the candidate's
ordinal-CDF segment. -/
theorem stableAttackAtVoter_eq_integral_segment
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C)
    (p : Lottery C) :
    stableAttackAtVoter sigma k voter a p =
      ∫ s : Real in (0 : Real)..1,
        (stableSegmentPoint sigma voter a p s) ^ k := by
  calc
    stableAttackAtVoter sigma k voter a p =
        vectorStableAttackAtVoter sigma k voter a (Lottery.realMass p) := by
      rfl
    _ = ∫ s : Real in (0 : Real)..1,
        (stableRankMass sigma voter a (Lottery.realMass p) s) ^ k :=
      vectorStableAttackAtVoter_eq_integral sigma k voter a
        (Lottery.realMass p)
    _ = ∫ s : Real in (0 : Real)..1,
        (stableSegmentPoint sigma voter a p s) ^ k := by
      apply intervalIntegral.integral_congr
      intro s _hs
      change (stableRankMass sigma voter a (Lottery.realMass p) s) ^ k =
        (stableSegmentPoint sigma voter a p s) ^ k
      rw [stableRankMass_realMass_eq]

theorem stableSegmentPoint_mem_Icc
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C) (p : Lottery C)
    {s : Real} (hs : s ∈ Set.Icc (0 : Real) 1) :
    stableSegmentPoint sigma voter a p s ∈ Set.Icc (0 : Real) 1 := by
  have hprefix0 := prefixMass_nonneg sigma voter p a
  have hprefix1 := prefixMass_le_one sigma voter p a
  have hmass0 := Lottery.realMass_nonneg p a
  have hmassPrefix := realMass_le_prefixMass sigma voter p a
  unfold stableSegmentPoint
  constructor
  · exact add_nonneg (sub_nonneg.mpr hprefix1)
      (mul_nonneg hs.1 hmass0)
  · have hsmass : s * Lottery.realMass p a ≤ Lottery.realMass p a :=
      (mul_le_mul_of_nonneg_right hs.2 hmass0).trans_eq (one_mul _)
    linarith

/-- At each tie priority, threshold discrepancy controls the CDF segment.
The factor three comes from recovering the candidate atom as the difference
of two prefixes. -/
theorem abs_stableSegmentPoint_sub_le
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) (a : C) (p q : Lottery C)
    {s : Real} (hs : s ∈ Set.Icc (0 : Real) 1) :
    |stableSegmentPoint sigma voter a p s -
        stableSegmentPoint sigma voter a q s| ≤
      3 * thresholdDiscrepancy sigma voter p q := by
  have hprefix :
      |prefixMass sigma voter p a - prefixMass sigma voter q a| ≤
        thresholdDiscrepancy sigma voter p q :=
    Finset.le_sup' (f := prefixDiscrepancy sigma voter p q)
      (Finset.mem_univ a)
  have hatom := abs_realMass_sub_le_two_thresholdDiscrepancy
    sigma voter p q a
  have htriangle :
      |-(prefixMass sigma voter p a - prefixMass sigma voter q a) +
          s * (Lottery.realMass p a - Lottery.realMass q a)| ≤
        |prefixMass sigma voter p a - prefixMass sigma voter q a| +
          |s| * |Lottery.realMass p a - Lottery.realMass q a| := by
    calc
      |-(prefixMass sigma voter p a - prefixMass sigma voter q a) +
          s * (Lottery.realMass p a - Lottery.realMass q a)| ≤
          |-(prefixMass sigma voter p a - prefixMass sigma voter q a)| +
            |s * (Lottery.realMass p a - Lottery.realMass q a)| := abs_add_le _ _
      _ = |prefixMass sigma voter p a - prefixMass sigma voter q a| +
          |s| * |Lottery.realMass p a - Lottery.realMass q a| := by
        rw [abs_neg, abs_mul]
  rw [abs_of_nonneg hs.1] at htriangle
  have hscaled :
      s * |Lottery.realMass p a - Lottery.realMass q a| ≤
        2 * thresholdDiscrepancy sigma voter p q := by
    calc
      s * |Lottery.realMass p a - Lottery.realMass q a| ≤
          1 * |Lottery.realMass p a - Lottery.realMass q a| :=
        mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
      _ ≤ 2 * thresholdDiscrepancy sigma voter p q := by simpa using hatom
  simp only [stableSegmentPoint]
  have hid :
      (1 - prefixMass sigma voter p a + s * Lottery.realMass p a) -
          (1 - prefixMass sigma voter q a + s * Lottery.realMass q a) =
        -(prefixMass sigma voter p a - prefixMass sigma voter q a) +
          s * (Lottery.realMass p a - Lottery.realMass q a) := by ring
  rw [hid]
  exact htriangle.trans (by linarith)

/-- The `k`th-power integrand is Lipschitz on the unit interval. -/
theorem stableSegmentPoint_pow_sub_le
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C)
    (p q : Lottery C) {s : Real} (hs : s ∈ Set.Icc (0 : Real) 1) :
    (stableSegmentPoint sigma voter a p s) ^ k -
        (stableSegmentPoint sigma voter a q s) ^ k ≤
      3 * (k : Real) * thresholdDiscrepancy sigma voter p q := by
  let x := stableSegmentPoint sigma voter a p s
  let y := stableSegmentPoint sigma voter a q s
  have hx := stableSegmentPoint_mem_Icc sigma voter a p hs
  have hy := stableSegmentPoint_mem_Icc sigma voter a q hs
  have hxy : |x - y| ≤ 3 * thresholdDiscrepancy sigma voter p q := by
    simpa [x, y] using abs_stableSegmentPoint_sub_le sigma voter a p q hs
  have hmax : max |x| |y| ≤ 1 := by
    rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    exact max_le hx.2 hy.2
  have hmax0 : 0 ≤ max |x| |y| :=
    (abs_nonneg x).trans (le_max_left _ _)
  have hpow : max |x| |y| ^ (k - 1) ≤ 1 :=
    pow_le_one₀ hmax0 hmax
  have hdelta0 : 0 ≤ thresholdDiscrepancy sigma voter p q :=
    thresholdDiscrepancy_nonneg sigma voter p q
  have hk0 : 0 ≤ (k : Real) := Nat.cast_nonneg k
  calc
    x ^ k - y ^ k ≤ |x ^ k - y ^ k| := le_abs_self _
    _ ≤ |x - y| * (k : Real) * max |x| |y| ^ (k - 1) :=
      abs_pow_sub_pow_le x y k
    _ ≤ (3 * thresholdDiscrepancy sigma voter p q) *
        (k : Real) * max |x| |y| ^ (k - 1) := by
      have hfirst := mul_le_mul_of_nonneg_right hxy hk0
      exact mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ ≤ (3 * thresholdDiscrepancy sigma voter p q) *
        (k : Real) * 1 := by
      exact mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (mul_nonneg (by norm_num) hdelta0) hk0)
    _ = 3 * (k : Real) * thresholdDiscrepancy sigma voter p q := by ring

/-- One-voter Stable attack drift under ordinal-CDF approximation. -/
theorem stableAttackAtVoter_sub_le_thresholdDiscrepancy
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C)
    (p q : Lottery C) :
    stableAttackAtVoter sigma k voter a p -
        stableAttackAtVoter sigma k voter a q ≤
      3 * (k : Real) * thresholdDiscrepancy sigma voter p q := by
  have hpint : IntervalIntegrable
      (fun s : Real ↦ (stableSegmentPoint sigma voter a p s) ^ k)
      MeasureTheory.volume 0 1 := by
    unfold stableSegmentPoint
    apply Continuous.intervalIntegrable
    fun_prop
  have hqint : IntervalIntegrable
      (fun s : Real ↦ (stableSegmentPoint sigma voter a q s) ^ k)
      MeasureTheory.volume 0 1 := by
    unfold stableSegmentPoint
    apply Continuous.intervalIntegrable
    fun_prop
  rw [stableAttackAtVoter_eq_integral_segment,
    stableAttackAtVoter_eq_integral_segment,
    ← intervalIntegral.integral_sub hpint hqint]
  calc
    (∫ s : Real in (0 : Real)..1,
        (stableSegmentPoint sigma voter a p s) ^ k -
          (stableSegmentPoint sigma voter a q s) ^ k) ≤
        ∫ _s : Real in (0 : Real)..1,
          3 * (k : Real) * thresholdDiscrepancy sigma voter p q := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (hpint.sub hqint) (Continuous.intervalIntegrable continuous_const 0 1)
      intro s hs
      exact stableSegmentPoint_pow_sub_le sigma k voter a p q hs
    _ = 3 * (k : Real) * thresholdDiscrepancy sigma voter p q := by
      simp

/-- Averaging the one-voter estimate preserves the same threshold-error
constant. -/
theorem stableAttack_sub_le_averageThresholdDiscrepancy
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (k : Nat) (a : C) (p q : Lottery C) :
    stableAttack sigma k a p - stableAttack sigma k a q ≤
      3 * (k : Real) * averageThresholdDiscrepancy sigma p q := by
  have hcard : 0 < (Fintype.card V : Real) := by
    exact_mod_cast Fintype.card_pos
  unfold stableAttack averageThresholdDiscrepancy finiteAverage
  rw [← sub_div, ← mul_div_assoc]
  apply (div_le_div_iff_of_pos_right hcard).2
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun voter _hvoter ↦
    stableAttackAtVoter_sub_le_thresholdDiscrepancy
      sigma k voter a p q

/-- An ordinal-CDF approximation of an exact Stable lottery is a
representative approximate Stable lottery. -/
theorem representativeApproxStable_of_averageThresholdDiscrepancy
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (k : Nat) (pStable p : Lottery C)
    (hstable : IsStableLottery sigma k pStable)
    (hsupport : p.support ⊆ pStable.support) (delta : Real)
    (hdelta : averageThresholdDiscrepancy sigma p pStable ≤ delta) :
    IsRepresentativeApproxStable sigma k (3 * (k : Real) * delta) p := by
  refine ⟨pStable, hstable, hsupport, ?_⟩
  intro a
  have hdrift := stableAttack_sub_le_averageThresholdDiscrepancy
    sigma k a p pStable
  have hscaled :
      3 * (k : Real) * averageThresholdDiscrepancy sigma p pStable ≤
        3 * (k : Real) * delta := by
    exact mul_le_mul_of_nonneg_left hdelta
      (mul_nonneg (by norm_num) (Nat.cast_nonneg k))
  have hdiff := hdrift.trans hscaled
  linarith [hstable a]

/-- A dimension-free empirical list represents an exact Stable lottery.
The list length and error depend only on `N` and `k`. -/
theorem exists_empiricalRepresentativeApproxStable
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (N : Nat) (hN : 0 < N) (sigma : Profile V C) (k : Nat) :
    ∃ L : KList (N ^ 4) C,
      IsRepresentativeApproxStable sigma k
        (42 * (k : Real) / (N : Real))
        (L.toLottery (Nat.pow_pos hN)) := by
  obtain ⟨pStable, hstable⟩ := exists_stableLottery sigma k
  obtain ⟨L, hrange, hdelta⟩ :=
    exists_empiricalList_averageThresholdDiscrepancy N hN sigma pStable
  refine ⟨L, ?_⟩
  have hrep := representativeApproxStable_of_averageThresholdDiscrepancy
    sigma k pStable (L.toLottery (Nat.pow_pos hN)) hstable
      (toLottery_support_subset_of_range_subset
        L (Nat.pow_pos hN) pStable hrange)
      (14 / (N : Real)) hdelta
  convert hrep using 1 <;> ring

/-- An absolute sample parameter making the representative Stable error at
most `1/11` when `k = 11`. -/
def boundedStableSampleN : Nat := 5082

theorem boundedStableSampleN_pos : 0 < boundedStableSampleN := by
  norm_num [boundedStableSampleN]

/-- The fixed representative Stable list used by the bounded-randomness
construction.  Its length is an absolute constant. -/
theorem exists_boundedRepresentativeApproxStable
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    ∃ L : KList (boundedStableSampleN ^ 4) C,
      IsRepresentativeApproxStable sigma 11 (1 / 11)
        (L.toLottery (Nat.pow_pos boundedStableSampleN_pos)) := by
  obtain ⟨L, hL⟩ := exists_empiricalRepresentativeApproxStable
    boundedStableSampleN boundedStableSampleN_pos sigma 11
  refine ⟨L, ?_⟩
  convert hL using 1 <;> norm_num [boundedStableSampleN]

end

end MetricVoting.Upstream


