-- Prove2me | Definitions.hex_ff.hex_dc.Def_MetricVoting_Upstream_EmpiricalThreshold
-- name    : MetricVoting_Upstream_EmpiricalThreshold
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:28:55.215609+00:00
-- url     : https://prove2.me/theorems/ffdc5f6f-9935-5cca-9797-9d618baf5cda
-- title:
--   Empirical approximation of ordinal thresholds
-- statement:
--   This file develops the finite, dimension-free empirical-process estimate used
--   when a lottery is replaced by a uniform ordered list.  Everything is expressed
--   as finite sums.  In particular, no measure-theoretic independence or external
--   concentration theorem is assumed.

import Definitions.hex_18.hex_62.Def_MetricVoting_SocialChoice_Basic
import Definitions.hex_b4.hex_0f.Def_MetricVoting_Stability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.Sort

/-!
# Empirical approximation of ordinal thresholds

This file develops the finite, dimension-free empirical-process estimate used
when a lottery is replaced by a uniform ordered list.  Everything is expressed
as finite sums.  In particular, no measure-theoretic independence or external
concentration theorem is assumed.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- The mass below a candidate in one voter's order, including the threshold. -/
def prefixMass {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (p : Lottery C) (c : C) : Real :=
  Lottery.eventProbability p
    {x : C | x = c ∨ Profile.RanksAbove sigma voter x c}

/-- Absolute CDF discrepancy at one voter and one ordinal threshold. -/
def prefixDiscrepancy {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (p q : Lottery C) (c : C) : Real :=
  |prefixMass sigma voter p c - prefixMass sigma voter q c|

/-- Supremum of the ordinal-prefix discrepancies for one voter. -/
def thresholdDiscrepancy {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (sigma : Profile V C) (voter : V)
    (p q : Lottery C) : Real :=
  Finset.univ.sup' Finset.univ_nonempty
    (prefixDiscrepancy sigma voter p q)

/-- Voter-average supremum ordinal-prefix discrepancy. -/
def averageThresholdDiscrepancy {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C] (sigma : Profile V C)
    (p q : Lottery C) : Real :=
  finiteAverage fun voter => thresholdDiscrepancy sigma voter p q

theorem prefixMass_nonneg {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (p : Lottery C) (c : C) :
    0 <= prefixMass sigma voter p c :=
  Lottery.eventProbability_nonneg _ _

theorem prefixMass_le_one {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (p : Lottery C) (c : C) :
    prefixMass sigma voter p c <= 1 :=
  Lottery.eventProbability_le_one _ _

theorem prefixDiscrepancy_nonneg {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (p q : Lottery C) (c : C) :
    0 <= prefixDiscrepancy sigma voter p q c :=
  abs_nonneg _

theorem prefixDiscrepancy_le_one {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (p q : Lottery C) (c : C) :
    prefixDiscrepancy sigma voter p q c <= 1 := by
  rw [prefixDiscrepancy, abs_le]
  constructor
  · linarith [prefixMass_nonneg sigma voter p c,
      prefixMass_le_one sigma voter q c]
  · linarith [prefixMass_nonneg sigma voter q c,
      prefixMass_le_one sigma voter p c]

theorem thresholdDiscrepancy_nonneg {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (sigma : Profile V C) (voter : V)
    (p q : Lottery C) :
    0 <= thresholdDiscrepancy sigma voter p q := by
  classical
  exact le_trans (prefixDiscrepancy_nonneg sigma voter p q (Classical.choice inferInstance))
    (Finset.le_sup' (f := prefixDiscrepancy sigma voter p q)
      (Finset.mem_univ (Classical.choice inferInstance)))

theorem thresholdDiscrepancy_le_one {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (sigma : Profile V C) (voter : V)
    (p q : Lottery C) :
    thresholdDiscrepancy sigma voter p q <= 1 := by
  classical
  apply Finset.sup'_le
  intro c _hc
  exact prefixDiscrepancy_le_one sigma voter p q c

/-- Product weight of an ordered list of independent samples from `p`. -/
def sampleWeight {C : Type v} {q : Nat} (p : Lottery C) (L : KList q C) : Real :=
  ∏ i : Fin q, Lottery.realMass p (L i)

theorem sampleWeight_nonneg {C : Type v} {q : Nat}
    (p : Lottery C) (L : KList q C) :
    0 <= sampleWeight p L := by
  exact Finset.prod_nonneg fun i _hi => Lottery.realMass_nonneg p (L i)

/-- Finite expectation under `q` independent samples from `p`. -/
def sampleExpectation {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) (F : KList q C -> Real) : Real :=
  ∑ L : KList q C, sampleWeight p L * F L

theorem sum_sampleWeight_eq_one {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) :
    ∑ L : KList q C, sampleWeight p L = 1 := by
  classical
  rw [show (∑ L : KList q C, sampleWeight p L) =
      ∑ L ∈ Fintype.piFinset (fun _ : Fin q => (Finset.univ : Finset C)),
        ∏ i : Fin q, Lottery.realMass p (L i) by simp [sampleWeight]]
  rw [Finset.sum_prod_piFinset]
  simp [Lottery.sum_realMass_eq_one]

theorem sampleExpectation_const {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) (r : Real) :
    sampleExpectation p (fun _ : KList q C => r) = r := by
  rw [sampleExpectation, ← Finset.sum_mul, sum_sampleWeight_eq_one]
  simp

theorem sampleExpectation_mono {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) {F G : KList q C -> Real}
    (hFG : ∀ L, F L <= G L) :
    sampleExpectation p F <= sampleExpectation p G := by
  unfold sampleExpectation
  exact Finset.sum_le_sum fun L _hL =>
    mul_le_mul_of_nonneg_left (hFG L) (sampleWeight_nonneg p L)

theorem sampleExpectation_nonneg {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) {F : KList q C -> Real} (hF : ∀ L, 0 <= F L) :
    0 <= sampleExpectation p F := by
  unfold sampleExpectation
  exact Finset.sum_nonneg fun L _hL =>
    mul_nonneg (sampleWeight_nonneg p L) (hF L)

/-- Product-factorization of the finite independent-sample expectation. -/
theorem sampleExpectation_prod {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) (g : Fin q -> C -> Real) :
    sampleExpectation p (fun L => ∏ i : Fin q, g i (L i)) =
      ∏ i : Fin q, Lottery.expectation p (g i) := by
  classical
  unfold sampleExpectation sampleWeight Lottery.expectation
  simp_rw [← Finset.prod_mul_distrib]
  rw [show (∑ L : KList q C,
      ∏ i : Fin q, Lottery.realMass p (L i) * g i (L i)) =
      ∑ L ∈ Fintype.piFinset (fun _ : Fin q => (Finset.univ : Finset C)),
        ∏ i : Fin q, Lottery.realMass p (L i) * g i (L i) by simp]
  simpa using (Finset.sum_prod_piFinset
    (s := (Finset.univ : Finset C))
    (g := fun i x => Lottery.realMass p x * g i x))

theorem sampleExpectation_coordinate {C : Type v} [Fintype C]
    {q : Nat} (p : Lottery C) (i : Fin q) (f : C -> Real) :
    sampleExpectation p (fun L => f (L i)) = Lottery.expectation p f := by
  classical
  have hprod := sampleExpectation_prod p
    (fun j x => if j = i then f x else 1)
  have hright :
      (∏ j : Fin q, Lottery.expectation p
        (fun x => if j = i then f x else 1)) = Lottery.expectation p f := by
    calc
      _ = ∏ j : Fin q,
          if j = i then Lottery.expectation p f else 1 := by
        apply Finset.prod_congr rfl
        intro j _hj
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, Lottery.expectation_one]
      _ = Lottery.expectation p f := by
        rw [Fintype.prod_ite_eq']
  rw [hright] at hprod
  simpa [Fintype.prod_ite_eq'] using hprod

theorem sampleExpectation_fin_sum {I : Type u} {C : Type v}
    [Fintype I] [Fintype C] {q : Nat}
    (p : Lottery C) (F : I -> KList q C -> Real) :
    sampleExpectation p (fun L => ∑ i : I, F i L) =
      ∑ i : I, sampleExpectation p (F i) := by
  unfold sampleExpectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sampleExpectation_div_const {C : Type v} [Fintype C]
    {q : Nat} (p : Lottery C) (F : KList q C -> Real) (r : Real) :
    sampleExpectation p (fun L => F L / r) = sampleExpectation p F / r := by
  unfold sampleExpectation
  simp_rw [← mul_div_assoc]
  rw [Finset.sum_div]

theorem sampleExpectation_sub {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) (F G : KList q C -> Real) :
    sampleExpectation p (fun L => F L - G L) =
      sampleExpectation p F - sampleExpectation p G := by
  unfold sampleExpectation
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

theorem abs_sub_sampleExpectation_le {C : Type v} [Fintype C]
    {q : Nat} (p : Lottery C) (a : Real) (F : KList q C -> Real) :
    |a - sampleExpectation p F| <=
      sampleExpectation p (fun L => |a - F L|) := by
  calc
    |a - sampleExpectation p F| =
        |sampleExpectation p (fun _ : KList q C => a) -
          sampleExpectation p F| := by
      rw [sampleExpectation_const]
    _ = |sampleExpectation p (fun L => a - F L)| := by
      rw [sampleExpectation_sub]
    _ = |∑ L : KList q C, sampleWeight p L * (a - F L)| := rfl
    _ <=
        ∑ L : KList q C, |sampleWeight p L * (a - F L)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ L : KList q C, sampleWeight p L * |a - F L| := by
      apply Finset.sum_congr rfl
      intro L _hL
      rw [abs_mul, abs_of_nonneg (sampleWeight_nonneg p L)]
    _ = sampleExpectation p (fun L => |a - F L|) := rfl

/-- A list with positive product weight only uses candidates in `p.support`. -/
theorem range_subset_support_of_sampleWeight_pos {C : Type v} [Fintype C]
    {q : Nat} (p : Lottery C) (L : KList q C) (hL : 0 < sampleWeight p L) :
    Set.range L ⊆ p.support := by
  classical
  intro c hc
  obtain ⟨i, rfl⟩ := hc
  have hmass : 0 < Lottery.realMass p (L i) := by
    by_contra hnot
    have hzero : Lottery.realMass p (L i) = 0 :=
      le_antisymm (le_of_not_gt hnot) (Lottery.realMass_nonneg p (L i))
    have : sampleWeight p L = 0 := by
      rw [sampleWeight]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
    linarith
  rw [PMF.mem_support_iff]
  intro hzero
  rw [Lottery.realMass, hzero] at hmass
  simp at hmass

/-- Weighted averaging with nonnegative weights produces a positive-weight
point no larger than the average. -/
theorem exists_le_sampleExpectation_of_nonneg {C : Type v} [Fintype C]
    [Nonempty C] {q : Nat} (p : Lottery C) (F : KList q C -> Real) :
    ∃ L : KList q C, 0 < sampleWeight p L ∧ F L <= sampleExpectation p F := by
  classical
  by_contra h
  push Not at h
  have hstrict : sampleExpectation p
      (fun _ : KList q C => sampleExpectation p F) <
      sampleExpectation p F := by
    unfold sampleExpectation
    apply Finset.sum_lt_sum
    · intro L _hL
      by_cases hw : sampleWeight p L = 0
      · simp [hw]
      · have hwpos : 0 < sampleWeight p L :=
          lt_of_le_of_ne (sampleWeight_nonneg p L) (Ne.symm hw)
        exact (mul_lt_mul_of_pos_left (h L hwpos) hwpos).le
    · have hsome : ∃ L : KList q C, sampleWeight p L ≠ 0 := by
        by_contra hall
        push Not at hall
        have : (∑ L : KList q C, sampleWeight p L) = 0 := by simp [hall]
        rw [sum_sampleWeight_eq_one] at this
        norm_num at this
      obtain ⟨L, hL⟩ := hsome
      have hwpos : 0 < sampleWeight p L :=
        lt_of_le_of_ne (sampleWeight_nonneg p L) (Ne.symm hL)
      exact ⟨L, Finset.mem_univ L,
        mul_lt_mul_of_pos_left (h L hwpos) hwpos⟩
  rw [sampleExpectation_const] at hstrict
  exact (lt_irrefl _ hstrict)

/-! ## Finite Rademacher moments -/

/-- A Rademacher sign encoded by a Boolean. -/
def rademacherSign (b : Bool) : Real := if b then 1 else -1

@[simp]
theorem rademacherSign_true : rademacherSign true = 1 := rfl

@[simp]
theorem rademacherSign_false : rademacherSign false = -1 := rfl

/-- A signed finite sum. -/
def signedSum {q : Nat} (a : Fin q -> Real) (epsilon : Fin q -> Bool) : Real :=
  ∑ i : Fin q, rademacherSign (epsilon i) * a i

/-- Uniform finite expectation over all sign vectors. -/
def signExpectation {q : Nat} (F : (Fin q -> Bool) -> Real) : Real :=
  (2 : Real) ^ (-(q : Int)) * ∑ epsilon : Fin q -> Bool, F epsilon

theorem sum_rademacherSign :
    ∑ b : Bool, rademacherSign b = 0 := by
  rw [Fintype.sum_bool]
  norm_num [rademacherSign]

theorem sum_rademacherSign_sq :
    ∑ b : Bool, rademacherSign b ^ 2 = 2 := by
  rw [Fintype.sum_bool]
  norm_num [rademacherSign]

theorem sum_rademacherSign_fourth :
    ∑ b : Bool, rademacherSign b ^ 4 = 2 := by
  rw [Fintype.sum_bool]
  norm_num [rademacherSign]

theorem signExpectation_const {q : Nat} (r : Real) :
    signExpectation (q := q) (fun _ => r) = r := by
  rw [signExpectation, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rw [nsmul_eq_mul]
  rw [zpow_neg, zpow_natCast]
  push_cast
  field_simp

theorem signExpectation_nonneg {q : Nat} {F : (Fin q -> Bool) -> Real}
    (hF : ∀ epsilon, 0 <= F epsilon) :
    0 <= signExpectation F := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun epsilon _ => hF epsilon)

theorem signExpectation_mono {q : Nat} {F G : (Fin q -> Bool) -> Real}
    (hFG : ∀ epsilon, F epsilon <= G epsilon) :
    signExpectation F <= signExpectation G := by
  unfold signExpectation
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun epsilon _ => hFG epsilon) (by positivity)

theorem signExpectation_add {q : Nat}
    (F G : (Fin q -> Bool) -> Real) :
    signExpectation (fun epsilon => F epsilon + G epsilon) =
      signExpectation F + signExpectation G := by
  simp [signExpectation, Finset.sum_add_distrib, mul_add]

theorem signExpectation_mul_const {q : Nat}
    (F : (Fin q -> Bool) -> Real) (r : Real) :
    signExpectation (fun epsilon => F epsilon * r) = signExpectation F * r := by
  simp [signExpectation, ← Finset.sum_mul]
  ring

theorem signExpectation_div_const {q : Nat}
    (F : (Fin q -> Bool) -> Real) (r : Real) :
    signExpectation (fun epsilon => F epsilon / r) = signExpectation F / r := by
  change signExpectation (fun epsilon => F epsilon * r⁻¹) =
    signExpectation F * r⁻¹
  exact signExpectation_mul_const F r⁻¹

/-- Split a uniform sign vector into its first `q` coordinates and its last
coordinate. -/
theorem signExpectation_succ {q : Nat}
    (F : (Fin q -> Bool) -> Bool -> Real) :
    signExpectation (q := q + 1)
        (fun epsilon => F (fun i => epsilon i.castSucc) (epsilon (Fin.last q))) =
      signExpectation (q := q)
        (fun eta => (F eta false + F eta true) / 2) := by
  unfold signExpectation
  change (2 : Real) ^ (-(q + 1 : Int)) *
      (∑ epsilon : Fin (q + 1) -> Bool,
        (fun z : (Fin q -> Bool) × Bool => F z.1 z.2)
          (Fin.succFunEquiv Bool q epsilon)) = _
  have hsum :
      (∑ epsilon : Fin (q + 1) -> Bool,
        (fun z : (Fin q -> Bool) × Bool => F z.1 z.2)
          (Fin.succFunEquiv Bool q epsilon)) =
        ∑ z : (Fin q -> Bool) × Bool, F z.1 z.2 :=
    (Fin.succFunEquiv Bool q).sum_comp
      (fun z : (Fin q -> Bool) × Bool => F z.1 z.2)
  rw [hsum]
  simp only [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp only [Finset.sum_add_distrib]
  rw [show (-((q : Int) + 1)) = -(q : Int) - 1 by ring, zpow_sub₀]
  · simp_rw [add_div]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    ring
  · norm_num

theorem signedSum_succ {q : Nat} (a : Fin (q + 1) -> Real)
    (epsilon : Fin (q + 1) -> Bool) :
    signedSum a epsilon =
      signedSum (fun i : Fin q => a i.castSucc)
          (fun i : Fin q => epsilon i.castSucc) +
        rademacherSign (epsilon (Fin.last q)) * a (Fin.last q) := by
  rw [signedSum, Fin.sum_univ_castSucc]
  rfl

/-- Exact second moment of a finite Rademacher sum. -/
theorem signExpectation_signedSum_sq {q : Nat} (a : Fin q -> Real) :
    signExpectation (fun epsilon => signedSum a epsilon ^ 2) =
      ∑ i : Fin q, a i ^ 2 := by
  induction q with
  | zero =>
      simp [signedSum, signExpectation]
  | succ q ih =>
      rw [show signExpectation (fun epsilon : Fin (q + 1) -> Bool =>
          signedSum a epsilon ^ 2) =
          signExpectation (fun epsilon : Fin (q + 1) -> Bool =>
            ((signedSum (fun i : Fin q => a i.castSucc)
                (fun i : Fin q => epsilon i.castSucc)) +
              rademacherSign (epsilon (Fin.last q)) * a (Fin.last q)) ^ 2) by
            congr 1
            funext epsilon
            rw [signedSum_succ]]
      rw [signExpectation_succ (F := fun eta b =>
        (signedSum (fun i : Fin q => a i.castSucc) eta +
          rademacherSign b * a (Fin.last q)) ^ 2)]
      simp only [rademacherSign_false, rademacherSign_true]
      simp_rw [show ∀ (x y : Real),
          ((x + -1 * y) ^ 2 + (x + 1 * y) ^ 2) / 2 = x ^ 2 + y ^ 2 by
        intro x y
        ring]
      rw [signExpectation_add, ih, signExpectation_const,
        Fin.sum_univ_castSucc]

/-- Exact fourth moment of a finite Rademacher sum. -/
theorem signExpectation_signedSum_fourth {q : Nat} (a : Fin q -> Real) :
    signExpectation (fun epsilon => signedSum a epsilon ^ 4) =
      3 * (∑ i : Fin q, a i ^ 2) ^ 2 -
        2 * ∑ i : Fin q, a i ^ 4 := by
  induction q with
  | zero =>
      simp [signedSum, signExpectation]
  | succ q ih =>
      rw [show signExpectation (fun epsilon : Fin (q + 1) -> Bool =>
          signedSum a epsilon ^ 4) =
          signExpectation (fun epsilon : Fin (q + 1) -> Bool =>
            ((signedSum (fun i : Fin q => a i.castSucc)
                (fun i : Fin q => epsilon i.castSucc)) +
              rademacherSign (epsilon (Fin.last q)) * a (Fin.last q)) ^ 4) by
            congr 1
            funext epsilon
            rw [signedSum_succ]]
      rw [signExpectation_succ (F := fun eta b =>
        (signedSum (fun i : Fin q => a i.castSucc) eta +
          rademacherSign b * a (Fin.last q)) ^ 4)]
      simp only [rademacherSign_false, rademacherSign_true]
      simp_rw [show ∀ (x y : Real),
          ((x + -1 * y) ^ 4 + (x + 1 * y) ^ 4) / 2 =
            x ^ 4 + x ^ 2 * (6 * y ^ 2) + y ^ 4 by
        intro x y
        ring]
      rw [signExpectation_add, signExpectation_add,
        ih, signExpectation_mul_const,
        signExpectation_signedSum_sq, signExpectation_const,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      ring

/-- Fourth-moment upper bound when all coefficients lie in `[0,1]`. -/
theorem signExpectation_signedSum_fourth_le {q : Nat} (a : Fin q -> Real)
    (ha0 : ∀ i, 0 <= a i) (ha1 : ∀ i, a i <= 1) :
    signExpectation (fun epsilon => signedSum a epsilon ^ 4) <=
      3 * (q : Real) ^ 2 := by
  rw [signExpectation_signedSum_fourth]
  have hs : (∑ i : Fin q, a i ^ 2) <= q := by
    calc
      (∑ i : Fin q, a i ^ 2) <= ∑ _i : Fin q, (1 : Real) := by
        apply Finset.sum_le_sum
        intro i _hi
        nlinarith [ha0 i, ha1 i]
      _ = q := by simp
  have hs0 : 0 <= ∑ i : Fin q, a i ^ 2 :=
    Finset.sum_nonneg fun i _hi => sq_nonneg (a i)
  have hfourth : 0 <= ∑ i : Fin q, a i ^ 4 :=
    Finset.sum_nonneg fun i _hi => by positivity
  nlinarith [sq_nonneg ((q : Real) - ∑ i : Fin q, a i ^ 2)]

theorem signExpectation_fin_sum {q r : Nat}
    (F : Fin r -> (Fin q -> Bool) -> Real) :
    signExpectation (fun epsilon => ∑ k : Fin r, F k epsilon) =
      ∑ k : Fin r, signExpectation (F k) := by
  unfold signExpectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Maximum absolute signed sum over `q+1` coefficient vectors. -/
def signSup {q : Nat} (A : Fin (q + 1) -> Fin q -> Real)
    (epsilon : Fin q -> Bool) : Real :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k => |signedSum (A k) epsilon|)

theorem signSup_nonneg {q : Nat} (A : Fin (q + 1) -> Fin q -> Real)
    (epsilon : Fin q -> Bool) :
    0 <= signSup A epsilon := by
  exact le_trans (abs_nonneg (signedSum (A 0) epsilon))
    (Finset.le_sup' (f := fun k => |signedSum (A k) epsilon|)
      (Finset.mem_univ 0))

theorem signSup_fourth_le_sum {q : Nat}
    (A : Fin (q + 1) -> Fin q -> Real) (epsilon : Fin q -> Bool) :
    signSup A epsilon ^ 4 <=
      ∑ k : Fin (q + 1), signedSum (A k) epsilon ^ 4 := by
  classical
  obtain ⟨k, _hk, hmax⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin (q + 1)))) Finset.univ_nonempty
    (fun k => |signedSum (A k) epsilon|)
  rw [signSup, hmax, ← abs_pow, abs_of_nonneg (by positivity)]
  exact Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin (q + 1))))
    (f := fun j : Fin (q + 1) => signedSum (A j) epsilon ^ 4)
    (fun j _hj => by positivity) (Finset.mem_univ k)

/-- Fourth moment of a maximum over a chain-sized family.  The family has
`q+1` members, which is the only cardinality entering the bound. -/
theorem signExpectation_signSup_fourth_le {q : Nat}
    (A : Fin (q + 1) -> Fin q -> Real)
    (hA0 : ∀ k i, 0 <= A k i) (hA1 : ∀ k i, A k i <= 1) :
    signExpectation (fun epsilon => signSup A epsilon ^ 4) <=
      3 * (q + 1 : Real) * (q : Real) ^ 2 := by
  calc
    signExpectation (fun epsilon => signSup A epsilon ^ 4) <=
        signExpectation (fun epsilon =>
          ∑ k : Fin (q + 1), signedSum (A k) epsilon ^ 4) :=
      signExpectation_mono fun epsilon => signSup_fourth_le_sum A epsilon
    _ = ∑ k : Fin (q + 1),
          signExpectation (fun epsilon => signedSum (A k) epsilon ^ 4) :=
      signExpectation_fin_sum _
    _ <= ∑ _k : Fin (q + 1), 3 * (q : Real) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _hk
      exact signExpectation_signedSum_fourth_le (A k) (hA0 k) (hA1 k)
    _ = 3 * (q + 1 : Real) * (q : Real) ^ 2 := by
      simp
      ring

/-- A dimension-free first-moment bound at fourth-power sample sizes.  The
rate `7/N` obtained after division by the sample size is deliberately weaker
than DKW, but follows from only the elementary fourth-moment calculation
above. -/
theorem signExpectation_signSup_pow_four_le (N : Nat) (hN : 0 < N)
    (A : Fin (N ^ 4 + 1) -> Fin (N ^ 4) -> Real)
    (hA0 : ∀ k i, 0 <= A k i) (hA1 : ∀ k i, A k i <= 1) :
    signExpectation (fun epsilon => signSup A epsilon) <=
      7 * (N : Real) ^ 3 := by
  let a : Real := (N : Real) ^ 3
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hpoint : ∀ epsilon,
      signSup A epsilon <= a + signSup A epsilon ^ 4 / a ^ 3 := by
    intro epsilon
    have hM0 : 0 <= signSup A epsilon := signSup_nonneg A epsilon
    by_cases hMa : signSup A epsilon <= a
    · exact hMa.trans
        (le_add_of_nonneg_right (div_nonneg (by positivity) (by positivity)))
    · have haM : a <= signSup A epsilon := le_of_not_ge hMa
      have hcube : a ^ 3 <= signSup A epsilon ^ 3 :=
        pow_le_pow_left₀ ha.le haM 3
      have hmul : signSup A epsilon * a ^ 3 <= signSup A epsilon ^ 4 := by
        calc
          signSup A epsilon * a ^ 3 <=
              signSup A epsilon * signSup A epsilon ^ 3 :=
            mul_le_mul_of_nonneg_left hcube hM0
          _ = signSup A epsilon ^ 4 := by ring
      have hdiv : signSup A epsilon <= signSup A epsilon ^ 4 / a ^ 3 :=
        (le_div_iff₀ (pow_pos ha 3)).2 hmul
      exact hdiv.trans (le_add_of_nonneg_left ha.le)
  calc
    signExpectation (fun epsilon => signSup A epsilon) <=
        signExpectation (fun epsilon =>
          a + signSup A epsilon ^ 4 / a ^ 3) :=
      signExpectation_mono hpoint
    _ = a + signExpectation (fun epsilon => signSup A epsilon ^ 4) / a ^ 3 := by
      rw [signExpectation_add, signExpectation_const]
      change a + signExpectation
          (fun epsilon => signSup A epsilon ^ 4 * (a ^ 3)⁻¹) = _
      rw [signExpectation_mul_const]
      simp [div_eq_mul_inv]
    _ <= a + (3 * (N ^ 4 + 1 : Real) * (N ^ 4 : Real) ^ 2) / a ^ 3 := by
      gcongr
      simpa [Nat.cast_pow] using
        signExpectation_signSup_fourth_le A hA0 hA1
    _ <= 7 * (N : Real) ^ 3 := by
      have hNreal : (1 : Real) <= N := by exact_mod_cast hN
      dsimp [a]
      field_simp
      have hNfour : (1 : Real) <= (N : Real) ^ 4 := one_le_pow₀ hNreal
      nlinarith

/-! ## Nested prefix families -/

/-- For each possible cardinality, select the unique member of a nested
family having that cardinality, and use the empty set if no such member
exists. -/
def canonicalChainSet {T : Type u} {q : Nat}
    (S : T -> Finset (Fin q)) (k : Fin (q + 1)) : Finset (Fin q) := by
  classical
  exact if h : ∃ t : T, (S t).card = k.val then S (Classical.choose h) else ∅

/-- Indicator coefficients of the cardinality-indexed canonical chain. -/
def canonicalChainCoeff {T : Type u} {q : Nat}
    (S : T -> Finset (Fin q)) (k : Fin (q + 1)) (i : Fin q) : Real :=
  if i ∈ canonicalChainSet S k then 1 else 0

theorem canonicalChainCoeff_nonneg {T : Type u} {q : Nat}
    (S : T -> Finset (Fin q)) (k : Fin (q + 1)) (i : Fin q) :
    0 <= canonicalChainCoeff S k i := by
  classical
  by_cases hi : i ∈ canonicalChainSet S k
  · simp [canonicalChainCoeff, hi]
  · simp [canonicalChainCoeff, hi]

theorem canonicalChainCoeff_le_one {T : Type u} {q : Nat}
    (S : T -> Finset (Fin q)) (k : Fin (q + 1)) (i : Fin q) :
    canonicalChainCoeff S k i <= 1 := by
  classical
  by_cases hi : i ∈ canonicalChainSet S k
  · simp [canonicalChainCoeff, hi]
  · simp [canonicalChainCoeff, hi]

theorem exists_canonicalChainSet_eq {T : Type u} {q : Nat}
    (S : T -> Finset (Fin q))
    (hchain : ∀ s t, S s ⊆ S t ∨ S t ⊆ S s) (t : T) :
    ∃ k : Fin (q + 1), canonicalChainSet S k = S t := by
  classical
  have hcard : (S t).card < q + 1 := by
    exact Nat.lt_succ_of_le (by
      simpa using Finset.card_le_card (Finset.subset_univ (S t)))
  let k : Fin (q + 1) := ⟨(S t).card, hcard⟩
  refine ⟨k, ?_⟩
  rw [canonicalChainSet, dif_pos (show ∃ s, (S s).card = k.val from ⟨t, rfl⟩)]
  have hchosen := Classical.choose_spec
    (show ∃ s, (S s).card = k.val from ⟨t, rfl⟩)
  have hcards : (S (Classical.choose
      (show ∃ s, (S s).card = k.val from ⟨t, rfl⟩))).card = (S t).card := by
    exact hchosen
  rcases hchain (Classical.choose
      (show ∃ s, (S s).card = k.val from ⟨t, rfl⟩)) t with hsub | hsub
  · exact Finset.eq_of_subset_of_card_le hsub hcards.ge
  · exact (Finset.eq_of_subset_of_card_le hsub hcards.le).symm

theorem abs_signedSum_le_signSup_of_chain {T : Type u} {q : Nat}
    (S : T -> Finset (Fin q))
    (hchain : ∀ s t, S s ⊆ S t ∨ S t ⊆ S s)
    (t : T) (epsilon : Fin q -> Bool) :
    |signedSum (fun i => if i ∈ S t then 1 else 0) epsilon| <=
      signSup (canonicalChainCoeff S) epsilon := by
  classical
  obtain ⟨k, hk⟩ := exists_canonicalChainSet_eq S hchain t
  calc
    |signedSum (fun i => if i ∈ S t then 1 else 0) epsilon| =
        |signedSum (canonicalChainCoeff S k) epsilon| := by
      congr 2
      funext i
      simp [canonicalChainCoeff, hk]
    _ <= signSup (canonicalChainCoeff S) epsilon := by
      exact Finset.le_sup'
        (f := fun j => |signedSum (canonicalChainCoeff S j) epsilon|)
        (Finset.mem_univ k)

/-- Expected maximum signed prefix sum for an arbitrary nested finite family. -/
theorem signExpectation_chain_max_pow_four_le (N : Nat) (hN : 0 < N)
    {T : Type u} (S : T -> Finset (Fin (N ^ 4)))
    (_hchain : ∀ s t, S s ⊆ S t ∨ S t ⊆ S s) :
    signExpectation (fun epsilon =>
        Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin (N ^ 4 + 1) =>
            |signedSum (canonicalChainCoeff S k) epsilon|)) <=
      7 * (N : Real) ^ 3 := by
  exact signExpectation_signSup_pow_four_le N hN (canonicalChainCoeff S)
    (canonicalChainCoeff_nonneg S) (canonicalChainCoeff_le_one S)

/-! ## Ordinal prefix chains -/

/-- Sample indices whose sampled candidate lies weakly below a threshold in
one voter's order. -/
def samplePrefixIndices {V : Type u} {C : Type v} {q : Nat}
    (sigma : Profile V C) (voter : V) (L : KList q C) (c : C) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun i =>
    L i = c ∨ Profile.RanksAbove sigma voter (L i) c

@[simp]
theorem mem_samplePrefixIndices {V : Type u} {C : Type v} {q : Nat}
    (sigma : Profile V C) (voter : V) (L : KList q C) (c : C) (i : Fin q) :
    i ∈ samplePrefixIndices sigma voter L c ↔
      L i = c ∨ Profile.RanksAbove sigma voter (L i) c := by
  classical
  simp [samplePrefixIndices]

theorem samplePrefixIndices_chain {V : Type u} {C : Type v} {q : Nat}
    (sigma : Profile V C) (voter : V) (L : KList q C) (c d : C) :
    samplePrefixIndices sigma voter L c ⊆
        samplePrefixIndices sigma voter L d ∨
      samplePrefixIndices sigma voter L d ⊆
        samplePrefixIndices sigma voter L c := by
  classical
  letI : LinearOrder C := sigma voter
  rcases le_total c d with hcd | hdc
  · left
    intro i hi
    rw [mem_samplePrefixIndices] at hi ⊢
    change L i = d ∨ L i < d
    change L i = c ∨ L i < c at hi
    have hle : L i <= c := by
      rcases hi with hi | hi
      · exact le_of_eq hi
      · exact le_of_lt hi
    exact eq_or_lt_of_le (hle.trans hcd)
  · right
    intro i hi
    rw [mem_samplePrefixIndices] at hi ⊢
    change L i = c ∨ L i < c
    change L i = d ∨ L i < d at hi
    have hle : L i <= d := by
      rcases hi with hi | hi
      · exact le_of_eq hi
      · exact le_of_lt hi
    exact eq_or_lt_of_le (hle.trans hdc)

/-- Rademacher maximum over one voter's ordinal prefixes. -/
def rademacherPrefixSup {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    {q : Nat} (sigma : Profile V C) (voter : V) (L : KList q C)
    (epsilon : Fin q -> Bool) : Real :=
  Finset.univ.sup' Finset.univ_nonempty fun c =>
    |signedSum
      (fun i => if i ∈ samplePrefixIndices sigma voter L c then 1 else 0)
      epsilon|

theorem rademacherPrefixSup_nonneg {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] {q : Nat} (sigma : Profile V C) (voter : V)
    (L : KList q C) (epsilon : Fin q -> Bool) :
    0 <= rademacherPrefixSup sigma voter L epsilon := by
  classical
  let c : C := Classical.choice inferInstance
  exact le_trans (abs_nonneg (signedSum
      (fun i => if i ∈ samplePrefixIndices sigma voter L c then 1 else 0)
      epsilon))
    (Finset.le_sup' (f := fun d => |signedSum
      (fun i => if i ∈ samplePrefixIndices sigma voter L d then 1 else 0)
      epsilon|) (Finset.mem_univ c))

theorem rademacherPrefixSup_le_signSup {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] {q : Nat} (sigma : Profile V C) (voter : V)
    (L : KList q C) (epsilon : Fin q -> Bool) :
    rademacherPrefixSup sigma voter L epsilon <=
      signSup (canonicalChainCoeff
        (samplePrefixIndices sigma voter L)) epsilon := by
  classical
  unfold rademacherPrefixSup
  apply Finset.sup'_le
  intro c _hc
  exact abs_signedSum_le_signSup_of_chain
    (samplePrefixIndices sigma voter L)
    (samplePrefixIndices_chain sigma voter L) c epsilon

/-- Dimension-free Rademacher bound for every finite ordinal profile. -/
theorem signExpectation_rademacherPrefixSup_le {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (N : Nat) (hN : 0 < N)
    (sigma : Profile V C) (voter : V) (L : KList (N ^ 4) C) :
    signExpectation (fun epsilon =>
        rademacherPrefixSup sigma voter L epsilon) <=
      7 * (N : Real) ^ 3 := by
  calc
    signExpectation (fun epsilon =>
        rademacherPrefixSup sigma voter L epsilon) <=
        signExpectation (fun epsilon => signSup
          (canonicalChainCoeff (samplePrefixIndices sigma voter L)) epsilon) :=
      signExpectation_mono fun epsilon =>
        rademacherPrefixSup_le_signSup sigma voter L epsilon
    _ <= 7 * (N : Real) ^ 3 :=
      signExpectation_signSup_pow_four_le N hN _
        (canonicalChainCoeff_nonneg _) (canonicalChainCoeff_le_one _)

/-! ## Empirical ordinal CDFs -/

/-- Indicator of a weak ordinal prefix. -/
def prefixIndicator {V : Type u} {C : Type v}
    (sigma : Profile V C) (voter : V) (c x : C) : Real := by
  classical
  exact if x = c ∨ Profile.RanksAbove sigma voter x c then 1 else 0

theorem prefixMass_eq_expectation_prefixIndicator
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (p : Lottery C) (c : C) :
    prefixMass sigma voter p c =
      Lottery.expectation p (prefixIndicator sigma voter c) := by
  classical
  unfold prefixMass Lottery.eventProbability Lottery.expectation prefixIndicator
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hxc : x = c ∨ Profile.RanksAbove sigma voter x c
  · simp [hxc]
  · simp [hxc]

/-- Event probability under a uniform ordered list is the corresponding
finite average of entry indicators. -/
theorem eventProbability_toLottery_eq_finiteAverage
    {C : Type v} [Fintype C] {q : Nat} (L : KList q C) (hq : 0 < q)
    (S : Set C) :
    Lottery.eventProbability (L.toLottery hq) S =
      finiteAverage (fun i : Fin q => S.indicator (fun _ => (1 : Real)) (L i)) := by
  classical
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [Lottery.eventProbability_eq_toOuterMeasure]
  unfold KList.toLottery
  rw [PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype_apply]
  unfold finiteAverage
  rw [ENNReal.toReal_div]
  congr 1
  rw [Fintype.card_subtype]
  push_cast
  simpa only [Set.indicator_apply] using
    (Finset.sum_boole (R := Real) (fun i : Fin q => L i ∈ S)
      (Finset.univ : Finset (Fin q))).symm

theorem prefixMass_toLottery_eq_finiteAverage
    {V : Type u} {C : Type v} [Fintype C] {q : Nat}
    (sigma : Profile V C) (voter : V) (L : KList q C) (hq : 0 < q)
    (c : C) :
    prefixMass sigma voter (L.toLottery hq) c =
      finiteAverage (fun i : Fin q =>
        prefixIndicator sigma voter c (L i)) := by
  classical
  rw [prefixMass]
  rw [eventProbability_toLottery_eq_finiteAverage L hq]
  congr 1
  funext i
  by_cases hi : L i = c ∨ Profile.RanksAbove sigma voter (L i) c
  · simp [prefixIndicator, hi]
  · simp [prefixIndicator, hi]

/-- Each empirical prefix mass is unbiased. -/
theorem sampleExpectation_prefixMass_toLottery
    {V : Type u} {C : Type v} [Fintype C] {q : Nat}
    (sigma : Profile V C) (voter : V) (p : Lottery C) (hq : 0 < q)
    (c : C) :
    sampleExpectation p
        (fun L : KList q C => prefixMass sigma voter (L.toLottery hq) c) =
      prefixMass sigma voter p c := by
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  simp_rw [prefixMass_toLottery_eq_finiteAverage sigma voter _ hq c]
  unfold finiteAverage
  rw [sampleExpectation_div_const, sampleExpectation_fin_sum]
  simp_rw [sampleExpectation_coordinate]
  rw [prefixMass_eq_expectation_prefixIndicator]
  simp [Fintype.card_fin, hq.ne']

/-! ## Finite symmetrization -/

/-- Supremum CDF distance between two empirical lists. -/
def empiricalPairDiscrepancy {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] {q : Nat} (sigma : Profile V C)
    (voter : V) (hq : 0 < q) (L M : KList q C) : Real :=
  thresholdDiscrepancy sigma voter (L.toLottery hq) (M.toLottery hq)

theorem empiricalPairDiscrepancy_nonneg {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] {q : Nat} (sigma : Profile V C)
    (voter : V) (hq : 0 < q) (L M : KList q C) :
    0 <= empiricalPairDiscrepancy sigma voter hq L M :=
  thresholdDiscrepancy_nonneg _ _ _ _

/-- Ghost-sample (Jensen) step of finite symmetrization. -/
theorem thresholdDiscrepancy_le_ghostExpectation
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C] {q : Nat}
    (sigma : Profile V C) (voter : V) (p : Lottery C) (hq : 0 < q)
    (L : KList q C) :
    thresholdDiscrepancy sigma voter (L.toLottery hq) p <=
      sampleExpectation p (fun M =>
        empiricalPairDiscrepancy sigma voter hq L M) := by
  classical
  unfold thresholdDiscrepancy
  apply Finset.sup'_le
  intro c _hc
  calc
    prefixDiscrepancy sigma voter (L.toLottery hq) p c =
        |prefixMass sigma voter (L.toLottery hq) c -
          sampleExpectation p (fun M : KList q C =>
            prefixMass sigma voter (M.toLottery hq) c)| := by
      rw [prefixDiscrepancy, sampleExpectation_prefixMass_toLottery]
    _ <= sampleExpectation p (fun M : KList q C =>
          |prefixMass sigma voter (L.toLottery hq) c -
            prefixMass sigma voter (M.toLottery hq) c|) :=
      abs_sub_sampleExpectation_le p _ _
    _ <= sampleExpectation p (fun M =>
          empiricalPairDiscrepancy sigma voter hq L M) := by
      apply sampleExpectation_mono
      intro M
      exact Finset.le_sup'
        (f := prefixDiscrepancy sigma voter (L.toLottery hq) (M.toLottery hq))
        (Finset.mem_univ c)

theorem sampleExpectation_thresholdDiscrepancy_le_pair
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C] {q : Nat}
    (sigma : Profile V C) (voter : V) (p : Lottery C) (hq : 0 < q) :
    sampleExpectation p (fun L : KList q C =>
        thresholdDiscrepancy sigma voter (L.toLottery hq) p) <=
      sampleExpectation p (fun L : KList q C =>
        sampleExpectation p (fun M : KList q C =>
          empiricalPairDiscrepancy sigma voter hq L M)) :=
  sampleExpectation_mono p fun L =>
    thresholdDiscrepancy_le_ghostExpectation sigma voter p hq L

/-- First list after independently swapping each coordinate of a pair. -/
def swapFirst {C : Type v} {q : Nat} (epsilon : Fin q -> Bool)
    (L M : KList q C) : KList q C :=
  fun i => if epsilon i then L i else M i

/-- Second list after independently swapping each coordinate of a pair. -/
def swapSecond {C : Type v} {q : Nat} (epsilon : Fin q -> Bool)
    (L M : KList q C) : KList q C :=
  fun i => if epsilon i then M i else L i

/-- Coordinatewise swapping is an involutive equivalence on pairs of lists. -/
def pairSwapEquiv {C : Type v} {q : Nat} (epsilon : Fin q -> Bool) :
    (KList q C × KList q C) ≃ (KList q C × KList q C) where
  toFun z := ⟨swapFirst epsilon z.1 z.2, swapSecond epsilon z.1 z.2⟩
  invFun z := ⟨swapFirst epsilon z.1 z.2, swapSecond epsilon z.1 z.2⟩
  left_inv z := by
    rcases z with ⟨L, M⟩
    apply Prod.ext
    · funext i
      cases h : epsilon i <;> simp [swapFirst, swapSecond, h]
    · funext i
      cases h : epsilon i <;> simp [swapFirst, swapSecond, h]
  right_inv z := by
    rcases z with ⟨L, M⟩
    apply Prod.ext
    · funext i
      cases h : epsilon i <;> simp [swapFirst, swapSecond, h]
    · funext i
      cases h : epsilon i <;> simp [swapFirst, swapSecond, h]

theorem sampleWeight_swap_mul {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) (epsilon : Fin q -> Bool) (L M : KList q C) :
    sampleWeight p (swapFirst epsilon L M) *
        sampleWeight p (swapSecond epsilon L M) =
      sampleWeight p L * sampleWeight p M := by
  classical
  unfold sampleWeight
  calc
    (∏ i : Fin q, Lottery.realMass p (swapFirst epsilon L M i)) *
        (∏ i : Fin q, Lottery.realMass p (swapSecond epsilon L M i)) =
        ∏ i : Fin q,
          Lottery.realMass p (swapFirst epsilon L M i) *
            Lottery.realMass p (swapSecond epsilon L M i) := by
      rw [Finset.prod_mul_distrib]
    _ = ∏ i : Fin q,
          Lottery.realMass p (L i) * Lottery.realMass p (M i) := by
      apply Finset.prod_congr rfl
      intro i _hi
      cases h : epsilon i <;> simp [swapFirst, swapSecond, h, mul_comm]
    _ = (∏ i : Fin q, Lottery.realMass p (L i)) *
          ∏ i : Fin q, Lottery.realMass p (M i) := by
      rw [Finset.prod_mul_distrib]

/-- Expectation over an independent pair of sample lists. -/
def pairSampleExpectation {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) (H : KList q C -> KList q C -> Real) : Real :=
  ∑ z : KList q C × KList q C,
    sampleWeight p z.1 * sampleWeight p z.2 * H z.1 z.2

theorem pairSampleExpectation_mono {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) {F G : KList q C -> KList q C -> Real}
    (hFG : ∀ L M, F L M <= G L M) :
    pairSampleExpectation p F <= pairSampleExpectation p G := by
  unfold pairSampleExpectation
  apply Finset.sum_le_sum
  intro z _hz
  exact mul_le_mul_of_nonneg_left (hFG z.1 z.2)
    (mul_nonneg (sampleWeight_nonneg p z.1) (sampleWeight_nonneg p z.2))

theorem pairSampleExpectation_eq_nested {C : Type v} [Fintype C]
    {q : Nat} (p : Lottery C) (H : KList q C -> KList q C -> Real) :
    pairSampleExpectation p H =
      sampleExpectation p (fun L => sampleExpectation p (fun M => H L M)) := by
  unfold pairSampleExpectation sampleExpectation
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro L _hL
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _hM
  ring

theorem pairSampleExpectation_const {C : Type v} [Fintype C]
    {q : Nat} (p : Lottery C) (r : Real) :
    pairSampleExpectation p (fun (_ _ : KList q C) => r) = r := by
  rw [pairSampleExpectation_eq_nested]
  simp_rw [sampleExpectation_const]

theorem signExpectation_pairSampleExpectation {C : Type v} [Fintype C]
    {q r : Nat} (p : Lottery C)
    (H : (Fin r -> Bool) -> KList q C -> KList q C -> Real) :
    signExpectation (fun epsilon => pairSampleExpectation p (H epsilon)) =
      pairSampleExpectation p (fun L M => signExpectation (fun epsilon => H epsilon L M)) := by
  unfold signExpectation pairSampleExpectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _hz
  apply Finset.sum_congr rfl
  intro epsilon _hepsilon
  ring

/-- The product sampling law is invariant under independent coordinate
swaps. -/
theorem pairSampleExpectation_swap {C : Type v} [Fintype C] {q : Nat}
    (p : Lottery C) (epsilon : Fin q -> Bool)
    (H : KList q C -> KList q C -> Real) :
    pairSampleExpectation p H =
      pairSampleExpectation p (fun L M =>
        H (swapFirst epsilon L M) (swapSecond epsilon L M)) := by
  symm
  unfold pairSampleExpectation
  let e := pairSwapEquiv (C := C) epsilon
  calc
    (∑ z : KList q C × KList q C,
        sampleWeight p z.1 * sampleWeight p z.2 *
          H (swapFirst epsilon z.1 z.2) (swapSecond epsilon z.1 z.2)) =
        ∑ z : KList q C × KList q C,
          (sampleWeight p (e z).1 * sampleWeight p (e z).2) *
            H (e z).1 (e z).2 := by
      apply Finset.sum_congr rfl
      intro z _hz
      rw [show (e z).1 = swapFirst epsilon z.1 z.2 from rfl,
        show (e z).2 = swapSecond epsilon z.1 z.2 from rfl,
        sampleWeight_swap_mul]
    _ = ∑ z : KList q C × KList q C,
          sampleWeight p z.1 * sampleWeight p z.2 * H z.1 z.2 := by
      exact e.sum_comp (fun z =>
        sampleWeight p z.1 * sampleWeight p z.2 * H z.1 z.2)

theorem prefixIndicator_swap_sub {V : Type u} {C : Type v} {q : Nat}
    (sigma : Profile V C) (voter : V) (c : C)
    (epsilon : Fin q -> Bool) (L M : KList q C) (i : Fin q) :
    prefixIndicator sigma voter c (swapFirst epsilon L M i) -
        prefixIndicator sigma voter c (swapSecond epsilon L M i) =
      rademacherSign (epsilon i) *
        (prefixIndicator sigma voter c (L i) -
          prefixIndicator sigma voter c (M i)) := by
  cases h : epsilon i <;>
    simp [swapFirst, swapSecond, rademacherSign, h]

theorem prefixCoeff_eq_indicator {V : Type u} {C : Type v} {q : Nat}
    (sigma : Profile V C) (voter : V) (L : KList q C) (c : C)
    (i : Fin q) :
    (if i ∈ samplePrefixIndices sigma voter L c then (1 : Real) else 0) =
      prefixIndicator sigma voter c (L i) := by
  classical
  by_cases hi : L i = c ∨ Profile.RanksAbove sigma voter (L i) c
  · simp [mem_samplePrefixIndices, prefixIndicator, hi]
  · simp [mem_samplePrefixIndices, prefixIndicator, hi]

theorem prefixMass_swap_sub {V : Type u} {C : Type v} [Fintype C]
    {q : Nat} (sigma : Profile V C) (voter : V) (c : C)
    (hq : 0 < q) (epsilon : Fin q -> Bool) (L M : KList q C) :
    prefixMass sigma voter ((swapFirst epsilon L M).toLottery hq) c -
        prefixMass sigma voter ((swapSecond epsilon L M).toLottery hq) c =
      (signedSum (prefixIndicator sigma voter c ∘ L) epsilon -
        signedSum (prefixIndicator sigma voter c ∘ M) epsilon) / (q : Real) := by
  letI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [prefixMass_toLottery_eq_finiteAverage,
    prefixMass_toLottery_eq_finiteAverage]
  unfold finiteAverage
  simp only [Fintype.card_fin]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  unfold signedSum
  simp only [Function.comp_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [prefixIndicator_swap_sub]
  ring

/-- After coordinate swapping, the empirical-pair discrepancy is bounded by
the two Rademacher prefix maxima. -/
theorem empiricalPairDiscrepancy_swap_le {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] {q : Nat} (sigma : Profile V C)
    (voter : V) (hq : 0 < q) (epsilon : Fin q -> Bool)
    (L M : KList q C) :
    empiricalPairDiscrepancy sigma voter hq
        (swapFirst epsilon L M) (swapSecond epsilon L M) <=
      (rademacherPrefixSup sigma voter L epsilon +
        rademacherPrefixSup sigma voter M epsilon) / (q : Real) := by
  classical
  unfold empiricalPairDiscrepancy thresholdDiscrepancy
  apply Finset.sup'_le
  intro c _hc
  rw [prefixDiscrepancy, prefixMass_swap_sub sigma voter c hq]
  have hqreal : (0 : Real) < q := by exact_mod_cast hq
  rw [abs_div, show |(q : Real)| = (q : Real) from abs_of_pos hqreal]
  calc
    |signedSum (prefixIndicator sigma voter c ∘ L) epsilon -
        signedSum (prefixIndicator sigma voter c ∘ M) epsilon| / (q : Real) <=
        (|signedSum (prefixIndicator sigma voter c ∘ L) epsilon| +
          |signedSum (prefixIndicator sigma voter c ∘ M) epsilon|) /
            (q : Real) := by
      gcongr
      exact abs_sub _ _
    _ <= (rademacherPrefixSup sigma voter L epsilon +
        rademacherPrefixSup sigma voter M epsilon) / (q : Real) := by
      gcongr
      · rw [show signedSum (prefixIndicator sigma voter c ∘ L) epsilon =
            signedSum (fun i => if i ∈ samplePrefixIndices sigma voter L c
              then 1 else 0) epsilon by
            congr 1
            funext i
            exact (prefixCoeff_eq_indicator sigma voter L c i).symm]
        exact Finset.le_sup'
          (f := fun d => |signedSum
            (fun i => if i ∈ samplePrefixIndices sigma voter L d then 1 else 0)
            epsilon|) (Finset.mem_univ c)
      · rw [show signedSum (prefixIndicator sigma voter c ∘ M) epsilon =
            signedSum (fun i => if i ∈ samplePrefixIndices sigma voter M c
              then 1 else 0) epsilon by
            congr 1
            funext i
            exact (prefixCoeff_eq_indicator sigma voter M c i).symm]
        exact Finset.le_sup'
          (f := fun d => |signedSum
            (fun i => if i ∈ samplePrefixIndices sigma voter M d then 1 else 0)
            epsilon|) (Finset.mem_univ c)

/-- The independent-pair empirical discrepancy is bounded by the elementary
Rademacher estimate. -/
theorem pairSampleExpectation_empiricalPair_le {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (N : Nat) (hN : 0 < N)
    (sigma : Profile V C) (voter : V) (p : Lottery C) :
    pairSampleExpectation p (fun L M : KList (N ^ 4) C =>
        empiricalPairDiscrepancy sigma voter (Nat.pow_pos hN) L M) <=
      14 / (N : Real) := by
  let hq : 0 < N ^ 4 := Nat.pow_pos hN
  let H : KList (N ^ 4) C -> KList (N ^ 4) C -> Real :=
    fun L M => empiricalPairDiscrepancy sigma voter hq L M
  let G : (Fin (N ^ 4) -> Bool) ->
      KList (N ^ 4) C -> KList (N ^ 4) C -> Real :=
    fun epsilon L M =>
      (rademacherPrefixSup sigma voter L epsilon +
        rademacherPrefixSup sigma voter M epsilon) / (N ^ 4 : Real)
  have hsymm : pairSampleExpectation p H <=
      signExpectation (fun epsilon => pairSampleExpectation p (G epsilon)) := by
    calc
      pairSampleExpectation p H =
          signExpectation (fun _epsilon : Fin (N ^ 4) -> Bool =>
            pairSampleExpectation p H) :=
        (signExpectation_const _).symm
      _ <= signExpectation (fun epsilon =>
          pairSampleExpectation p (G epsilon)) := by
        apply signExpectation_mono
        intro epsilon
        rw [pairSampleExpectation_swap p epsilon H]
        apply pairSampleExpectation_mono
        intro L M
        simpa [H, G] using
          empiricalPairDiscrepancy_swap_le sigma voter hq epsilon L M
  calc
    pairSampleExpectation p (fun L M : KList (N ^ 4) C =>
        empiricalPairDiscrepancy sigma voter (Nat.pow_pos hN) L M) =
        pairSampleExpectation p H := by rfl
    _ <= signExpectation (fun epsilon =>
          pairSampleExpectation p (G epsilon)) := hsymm
    _ = pairSampleExpectation p (fun L M =>
          signExpectation (fun epsilon => G epsilon L M)) :=
      signExpectation_pairSampleExpectation p G
    _ <= pairSampleExpectation p
          (fun (_L _M : KList (N ^ 4) C) => 14 / (N : Real)) := by
      apply pairSampleExpectation_mono
      intro L M
      unfold G
      rw [signExpectation_div_const, signExpectation_add]
      have hnum :
          (signExpectation fun epsilon =>
            rademacherPrefixSup sigma voter L epsilon) +
              signExpectation (fun epsilon =>
                rademacherPrefixSup sigma voter M epsilon) <=
            14 * (N : Real) ^ 3 := by
        calc
          _ <= 7 * (N : Real) ^ 3 + 7 * (N : Real) ^ 3 := by
            gcongr
            · exact signExpectation_rademacherPrefixSup_le N hN sigma voter L
            · exact signExpectation_rademacherPrefixSup_le N hN sigma voter M
          _ = 14 * (N : Real) ^ 3 := by ring
      calc
        ((signExpectation fun epsilon =>
            rademacherPrefixSup sigma voter L epsilon) +
              signExpectation (fun epsilon =>
                rademacherPrefixSup sigma voter M epsilon)) / (N ^ 4 : Real) <=
            (14 * (N : Real) ^ 3) / (N ^ 4 : Real) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
        _ = 14 / (N : Real) := by
          field_simp
    _ = 14 / (N : Real) := pairSampleExpectation_const p _

/-- One-voter expected empirical ordinal-CDF discrepancy. -/
theorem sampleExpectation_thresholdDiscrepancy_le {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (N : Nat) (hN : 0 < N)
    (sigma : Profile V C) (voter : V) (p : Lottery C) :
    sampleExpectation p (fun L : KList (N ^ 4) C =>
        thresholdDiscrepancy sigma voter
          (L.toLottery (Nat.pow_pos hN)) p) <=
      14 / (N : Real) := by
  calc
    sampleExpectation p (fun L : KList (N ^ 4) C =>
        thresholdDiscrepancy sigma voter
          (L.toLottery (Nat.pow_pos hN)) p) <=
        sampleExpectation p (fun L : KList (N ^ 4) C =>
          sampleExpectation p (fun M : KList (N ^ 4) C =>
            empiricalPairDiscrepancy sigma voter (Nat.pow_pos hN) L M)) :=
      sampleExpectation_thresholdDiscrepancy_le_pair sigma voter p
        (Nat.pow_pos hN)
    _ = pairSampleExpectation p (fun L M : KList (N ^ 4) C =>
          empiricalPairDiscrepancy sigma voter (Nat.pow_pos hN) L M) :=
      (pairSampleExpectation_eq_nested p _).symm
    _ <= 14 / (N : Real) :=
      pairSampleExpectation_empiricalPair_le N hN sigma voter p

theorem sampleExpectation_finiteAverage {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] {q : Nat} (p : Lottery C)
    (F : V -> KList q C -> Real) :
    sampleExpectation p (fun L => finiteAverage (fun voter => F voter L)) =
      finiteAverage (fun voter => sampleExpectation p (F voter)) := by
  unfold finiteAverage
  rw [sampleExpectation_div_const]
  congr 1
  exact sampleExpectation_fin_sum p F

theorem finiteAverage_le_of_forall {V : Type u} [Fintype V] [Nonempty V]
    (a : V -> Real) (b : Real) (hab : ∀ voter, a voter <= b) :
    finiteAverage a <= b := by
  have hcard : (0 : Real) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos
  unfold finiteAverage
  rw [div_le_iff₀ hcard]
  calc
    ∑ voter : V, a voter <= ∑ _voter : V, b := by
      exact Finset.sum_le_sum fun voter _hvoter => hab voter
    _ = b * (Fintype.card V : Real) := by
      simp [nsmul_eq_mul, mul_comm]

/-- Expected voter-average ordinal-CDF discrepancy.  The bound is independent
of the numbers of voters and candidates. -/
theorem sampleExpectation_averageThresholdDiscrepancy_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (N : Nat) (hN : 0 < N)
    (sigma : Profile V C) (p : Lottery C) :
    sampleExpectation p (fun L : KList (N ^ 4) C =>
        averageThresholdDiscrepancy sigma
          (L.toLottery (Nat.pow_pos hN)) p) <=
      14 / (N : Real) := by
  rw [show sampleExpectation p (fun L : KList (N ^ 4) C =>
        averageThresholdDiscrepancy sigma
          (L.toLottery (Nat.pow_pos hN)) p) =
      finiteAverage (fun voter => sampleExpectation p
        (fun L : KList (N ^ 4) C => thresholdDiscrepancy sigma voter
          (L.toLottery (Nat.pow_pos hN)) p)) by
    unfold averageThresholdDiscrepancy
    exact sampleExpectation_finiteAverage p _]
  exact finiteAverage_le_of_forall _ _ fun voter =>
    sampleExpectation_thresholdDiscrepancy_le N hN sigma voter p

/-- Dimension-free empirical ordinal-threshold approximation.  A list of
length `N^4` suffices for error `14/N`; every list entry lies in the support of
the original lottery. -/
theorem exists_empiricalList_averageThresholdDiscrepancy
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (N : Nat) (hN : 0 < N)
    (sigma : Profile V C) (p : Lottery C) :
    ∃ L : KList (N ^ 4) C,
      Set.range L ⊆ p.support ∧
        averageThresholdDiscrepancy sigma
            (L.toLottery (Nat.pow_pos hN)) p <=
          14 / (N : Real) := by
  obtain ⟨L, hweight, hL⟩ := exists_le_sampleExpectation_of_nonneg p
    (fun L : KList (N ^ 4) C =>
      averageThresholdDiscrepancy sigma
        (L.toLottery (Nat.pow_pos hN)) p)
  refine ⟨L, range_subset_support_of_sampleWeight_pos p L hweight, ?_⟩
  exact hL.trans
    (sampleExpectation_averageThresholdDiscrepancy_le N hN sigma p)

/-- Tolerance-facing form: any `N` satisfying `14/N ≤ epsilon` gives the
required approximation, with sample size depending only on that tolerance
choice. -/
theorem exists_empiricalList_averageThresholdDiscrepancy_of_tolerance
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (epsilon : Real) (N : Nat) (hN : 0 < N)
    (herror : 14 / (N : Real) <= epsilon)
    (sigma : Profile V C) (p : Lottery C) :
    ∃ L : KList (N ^ 4) C,
      Set.range L ⊆ p.support ∧
        averageThresholdDiscrepancy sigma
            (L.toLottery (Nat.pow_pos hN)) p <= epsilon := by
  obtain ⟨L, hsupport, hL⟩ :=
    exists_empiricalList_averageThresholdDiscrepancy N hN sigma p
  exact ⟨L, hsupport, hL.trans herror⟩

end

end MetricVoting.Upstream


