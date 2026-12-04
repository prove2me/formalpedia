-- Prove2me | Definitions.hex_57.hex_22.Def_MetricVoting_Upstream_StableExistence
-- name    : MetricVoting_Upstream_StableExistence
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:56:17.0009+00:00
-- url     : https://prove2.me/theorems/57228e3c-fdd7-566e-980b-e2e2acaf8763
-- title:
--   Existence of exact Stable lotteries
-- statement:
--   The attack against `k` independent opponents is convex in the opponents'
--   lottery.  We expose that convexity through an integral representation which
--   also handles ties.  Sion's minimax theorem then supplies an exact Stable
--   lottery.  The diagonal value of the minimax game is proved by a finite
--   telescoping sum along each voter's ranking.

import Definitions.hex_c7.hex_bb.Def_MetricVoting_Upstream_Stable
import Definitions.hex_e8.hex_90.Def_MetricVoting_Upstream_MaximalExistence
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sion

/-!
# Existence of exact Stable lotteries

The attack against `k` independent opponents is convex in the opponents'
lottery.  We expose that convexity through an integral representation which
also handles ties.  Sion's minimax theorem then supplies an exact Stable
lottery.  The diagonal value of the minimax game is proved by a finite
telescoping sum along each voter's ranking.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal Interval
open Set

noncomputable section

universe u v

/-- The factor contributed by one opponent in the integral representation of
the tie-broken attack payoff. -/
def stableRankFactor {V : Type u} {C : Type v}
    (sigma : Profile V C) (voter : V) (a b : C) (t : Real) : Real := by
  classical
  exact if b = a then t
    else if Profile.RanksAbove sigma voter a b then 1 else 0

private theorem prod_stableRankFactor_of_best
    {V : Type u} {C : Type v} {k : Nat} [DecidableEq C]
    (sigma : Profile V C) (voter : V) (a : C) (S : KList k C)
    (hbest : forall i : Fin k,
      S i = a ∨ Profile.RanksAbove sigma voter a (S i))
    (t : Real) :
    (∏ i : Fin k, stableRankFactor sigma voter a (S i) t) =
      t ^ (Finset.univ.filter fun i : Fin k => S i = a).card := by
  classical
  calc
    (∏ i : Fin k, stableRankFactor sigma voter a (S i) t) =
        ∏ i : Fin k, if S i = a then t else 1 := by
      apply Finset.prod_congr rfl
      intro i _hi
      by_cases hia : S i = a
      · simp [stableRankFactor, hia]
      · have hirank : Profile.RanksAbove sigma voter a (S i) :=
          (hbest i).resolve_left hia
        simp [stableRankFactor, hia, hirank]
    _ = t ^ (Finset.univ.filter fun i : Fin k => S i = a).card := by
      rw [Finset.prod_ite]
      simp

private theorem prod_stableRankFactor_of_not_best
    {V : Type u} {C : Type v} {k : Nat} [DecidableEq C]
    (sigma : Profile V C) (voter : V) (a : C) (S : KList k C)
    (hbest : ¬forall i : Fin k,
      S i = a ∨ Profile.RanksAbove sigma voter a (S i))
    (t : Real) :
    (∏ i : Fin k, stableRankFactor sigma voter a (S i) t) = 0 := by
  classical
  push Not at hbest
  obtain ⟨i, hia, hirank⟩ := hbest
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [stableRankFactor, hia, hirank]

/-- The tie-breaking factor `1/(r+1)` is the integral of `t^r`.  This is the
pointwise identity behind convexity of Stable attacks. -/
theorem candidateBeatsListAtVoter_eq_integral
    {V : Type u} {C : Type v} {k : Nat}
    (sigma : Profile V C) (voter : V) (a : C) (S : KList k C) :
    candidateBeatsListAtVoter sigma voter a S =
      ∫ t : Real in 0..1,
        ∏ i : Fin k, stableRankFactor sigma voter a (S i) t := by
  classical
  unfold candidateBeatsListAtVoter
  split_ifs with hbest
  · simp_rw [prod_stableRankFactor_of_best sigma voter a S hbest]
    rw [integral_pow]
    norm_num
  · simp_rw [prod_stableRankFactor_of_not_best sigma voter a S hbest]
    simp

/-- The mass of candidates weakly below `a`, with the mass of `a` scaled by
the integration parameter. -/
def stableRankMass {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C)
    (p : C -> Real) (t : Real) : Real :=
  ∑ b : C, p b * stableRankFactor sigma voter a b t

/-- Polynomial version of the attack probability, defined for arbitrary real
vectors.  On the standard simplex it agrees with `stableAttackAtVoter`. -/
def vectorStableAttackAtVoter {V : Type u} {C : Type v}
    [Fintype C] (sigma : Profile V C) (k : Nat)
    (voter : V) (a : C) (p : C -> Real) : Real :=
  ∑ S : KList k C,
    (∏ i : Fin k, p (S i)) * candidateBeatsListAtVoter sigma voter a S

theorem vectorStableAttackAtVoter_eq_integral
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C)
    (p : C -> Real) :
    vectorStableAttackAtVoter sigma k voter a p =
      ∫ t : Real in 0..1, (stableRankMass sigma voter a p t) ^ k := by
  classical
  unfold vectorStableAttackAtVoter
  simp_rw [candidateBeatsListAtVoter_eq_integral]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro t _ht
    simp_rw [← Finset.prod_mul_distrib]
    rw [show
        (∑ S : KList k C,
            ∏ i : Fin k,
              p (S i) * stableRankFactor sigma voter a (S i) t) =
          ∑ S ∈ Fintype.piFinset
              (fun _ : Fin k => (Finset.univ : Finset C)),
            ∏ i : Fin k,
              p (S i) * stableRankFactor sigma voter a (S i) t by simp]
    simpa [stableRankMass, Finset.prod_const, Fintype.card_fin] using
      (Finset.sum_prod_piFinset
        (s := (Finset.univ : Finset C))
        (g := fun (_i : Fin k) b =>
          p b * stableRankFactor sigma voter a b t))
  · intro S _hS
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    apply continuous_finsetProd
    intro i _hi
    unfold stableRankFactor
    split_ifs <;> fun_prop

@[simp]
theorem vectorStableAttackAtVoter_simplex
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C)
    (p : stdSimplex Real C) :
    vectorStableAttackAtVoter sigma k voter a p =
      stableAttackAtVoter sigma k voter a (simplexLottery p) := by
  simp [vectorStableAttackAtVoter, stableAttackAtVoter,
    sampleExpectation, sampleWeight]

private theorem continuous_stableRankMass
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C) (p : C -> Real) :
    Continuous (stableRankMass sigma voter a p) := by
  unfold stableRankMass
  apply continuous_finsetSum
  intro b _hb
  apply Continuous.const_mul
  unfold stableRankFactor
  split_ifs <;> fun_prop

private theorem stableRankMass_nonneg
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C)
    {p : C -> Real} (hp : p ∈ stdSimplex Real C)
    {t : Real} (ht : t ∈ Set.Icc (0 : Real) 1) :
    0 <= stableRankMass sigma voter a p t := by
  unfold stableRankMass
  apply Finset.sum_nonneg
  intro b _hb
  apply mul_nonneg (hp.1 b)
  unfold stableRankFactor
  split_ifs <;> simp_all

private theorem stableRankMass_affine
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C)
    (p q : C -> Real) (alpha beta t : Real) :
    stableRankMass sigma voter a (alpha • p + beta • q) t =
      alpha * stableRankMass sigma voter a p t +
        beta * stableRankMass sigma voter a q t := by
  unfold stableRankMass
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _hb
  ring

/-- For a fixed voter and attacking candidate, the Stable attack polynomial is
convex on the opponents' simplex. -/
theorem convexOn_vectorStableAttackAtVoter
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C) :
    ConvexOn Real (stdSimplex Real C)
      (vectorStableAttackAtVoter sigma k voter a) := by
  refine ⟨convex_stdSimplex Real C, ?_⟩
  intro p hp q hq alpha beta halpha hbeta hab
  simp only [smul_eq_mul]
  rw [vectorStableAttackAtVoter_eq_integral,
    vectorStableAttackAtVoter_eq_integral,
    vectorStableAttackAtVoter_eq_integral]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_mono_on zero_le_one
      (((continuous_stableRankMass sigma voter a
        (alpha • p + beta • q)).pow k).intervalIntegrable
          (μ := MeasureTheory.volume) 0 1)
      (((continuous_stableRankMass sigma voter a p).pow k).const_mul alpha |>.add
        (((continuous_stableRankMass sigma voter a q).pow k).const_mul beta)
        |>.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    intro t ht
    rw [stableRankMass_affine]
    simpa only [smul_eq_mul] using
      (convexOn_pow k).2
        (stableRankMass_nonneg sigma voter a hp ht)
        (stableRankMass_nonneg sigma voter a hq ht)
        halpha hbeta hab
  · exact ((continuous_stableRankMass sigma voter a p).pow k).const_mul alpha
      |>.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  · exact ((continuous_stableRankMass sigma voter a q).pow k).const_mul beta
      |>.intervalIntegrable (μ := MeasureTheory.volume) 0 1

theorem continuous_vectorStableAttackAtVoter
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C) :
    Continuous (vectorStableAttackAtVoter sigma k voter a) := by
  unfold vectorStableAttackAtVoter
  fun_prop

/-- Polynomial extension of the voter-average Stable attack. -/
def vectorStableAttack {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (k : Nat)
    (a : C) (p : C -> Real) : Real :=
  finiteAverage fun voter =>
    vectorStableAttackAtVoter sigma k voter a p

@[simp]
theorem vectorStableAttack_simplex
    {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (a : C)
    (p : stdSimplex Real C) :
    vectorStableAttack sigma k a p =
      stableAttack sigma k a (simplexLottery p) := by
  simp [vectorStableAttack, stableAttack,
    vectorStableAttackAtVoter_simplex]

private theorem convexOn_finset_sum
    {E : Type*} [AddCommGroup E] [Module Real E]
    {I : Type*} (s : Finset I) (X : Set E) (f : I -> E -> Real)
    (hX : Convex Real X)
    (hf : ∀ i ∈ s, ConvexOn Real X (f i)) :
    ConvexOn Real X (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : Real) hX
  | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem convexOn_vectorStableAttack
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (a : C) :
    ConvexOn Real (stdSimplex Real C)
      (vectorStableAttack sigma k a) := by
  have hcard : 0 <= (Fintype.card V : Real)⁻¹ := by positivity
  have hsum : ConvexOn Real (stdSimplex Real C)
      (fun p => ∑ voter : V,
        vectorStableAttackAtVoter sigma k voter a p) :=
    convexOn_finset_sum Finset.univ (stdSimplex Real C)
      (fun voter => vectorStableAttackAtVoter sigma k voter a)
      (convex_stdSimplex Real C)
      (fun voter _ => convexOn_vectorStableAttackAtVoter sigma k voter a)
  change ConvexOn Real (stdSimplex Real C)
    (fun p => (∑ voter : V,
      vectorStableAttackAtVoter sigma k voter a p) /
        (Fintype.card V : Real))
  simpa [div_eq_mul_inv, mul_comm] using hsum.smul hcard

theorem continuous_vectorStableAttack
    {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (a : C) :
    Continuous (vectorStableAttack sigma k a) := by
  unfold vectorStableAttack finiteAverage
  apply Continuous.div_const
  apply continuous_finsetSum
  intro voter _hvoter
  exact continuous_vectorStableAttackAtVoter sigma k voter a

/-- Suffix mass on a finite linearly ordered set. -/
def suffixMassOn {C : Type v} [LinearOrder C]
    (s : Finset C) (w : C -> Real) (a : C) : Real :=
  ∑ b ∈ s, if a <= b then w b else 0

/-- Strict suffix mass on a finite linearly ordered set. -/
def strictSuffixMassOn {C : Type v} [LinearOrder C]
    (s : Finset C) (w : C -> Real) (a : C) : Real :=
  ∑ b ∈ s, if a < b then w b else 0

/-- Discrete fundamental theorem of calculus for suffix masses. -/
theorem sum_suffix_pow_sub
    {C : Type v} [LinearOrder C]
    (s : Finset C) (w : C -> Real) (k : Nat) :
    (∑ a ∈ s, (
      (suffixMassOn s w a) ^ (k + 1) -
        (strictSuffixMassOn s w a) ^ (k + 1))) =
      (∑ a ∈ s, w a) ^ (k + 1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
      by_cases hs : s.Nonempty
      · let m : C := s.min' hs
        have hm : m ∈ s := s.min'_mem hs
        let t : Finset C := s.erase m
        have ht : t ⊂ s := Finset.erase_ssubset hm
        have hmin : ∀ b ∈ t, m < b := by
          intro b hb
          simpa [m, t] using s.min'_lt_of_mem_erase_min' hs hb
        have hsuffix_m : suffixMassOn s w m = ∑ b ∈ s, w b := by
          unfold suffixMassOn
          apply Finset.sum_congr rfl
          intro b hb
          have hmb : m <= b := by simpa [m] using s.min'_le b hb
          rw [if_pos hmb]
        have hstrict_m : strictSuffixMassOn s w m = ∑ b ∈ t, w b := by
          unfold strictSuffixMassOn
          calc
            (∑ b ∈ s, if m < b then w b else 0) =
                ∑ b ∈ t, if m < b then w b else 0 := by
              symm
              apply Finset.sum_erase
              simp
            _ = ∑ b ∈ t, w b := by
              apply Finset.sum_congr rfl
              intro b hb
              simp [hmin b hb]
        have hsuffix_erase : ∀ a ∈ t,
            suffixMassOn s w a = suffixMassOn t w a := by
          intro a ha
          have hma : m < a := hmin a ha
          unfold suffixMassOn
          symm
          apply Finset.sum_erase
          simp [not_le_of_gt hma]
        have hstrict_erase : ∀ a ∈ t,
            strictSuffixMassOn s w a = strictSuffixMassOn t w a := by
          intro a ha
          have hma : m < a := hmin a ha
          unfold strictSuffixMassOn
          symm
          apply Finset.sum_erase
          simp [not_lt_of_ge hma.le]
        have hi := ih t ht
        rw [← Finset.add_sum_erase s
          (fun a => (suffixMassOn s w a) ^ (k + 1) -
            (strictSuffixMassOn s w a) ^ (k + 1)) hm]
        rw [hsuffix_m, hstrict_m]
        have hrest :
            (∑ a ∈ t, (
              (suffixMassOn s w a) ^ (k + 1) -
                (strictSuffixMassOn s w a) ^ (k + 1))) =
              (∑ a ∈ t, w a) ^ (k + 1) := by
          calc
            _ = ∑ a ∈ t, (
                (suffixMassOn t w a) ^ (k + 1) -
                  (strictSuffixMassOn t w a) ^ (k + 1)) := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [hsuffix_erase a ha, hstrict_erase a ha]
            _ = _ := hi
        rw [hrest]
        rw [← Finset.add_sum_erase s w hm]
        ring
      · simp only [Finset.not_nonempty_iff_eq_empty] at hs
        subst s
        simp [suffixMassOn, strictSuffixMassOn]

private theorem stableRankMass_eq_strictSuffix_add
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (a : C)
    (p : C -> Real) (t : Real) :
    stableRankMass sigma voter a p t =
      @strictSuffixMassOn C (sigma voter) Finset.univ p a + t * p a := by
  classical
  letI : LinearOrder C := sigma voter
  unfold stableRankMass strictSuffixMassOn
  calc
    (∑ b : C, p b * stableRankFactor sigma voter a b t) =
        ∑ b : C, (
          (if a < b then p b else 0) +
            (if b = a then t * p a else 0)) := by
      apply Finset.sum_congr rfl
      intro b _hb
      by_cases hba : b = a
      · subst b
        simp [stableRankFactor]
        ring
      · by_cases hab : a < b
        · simp [stableRankFactor, Profile.RanksAbove,
            Preference.ranksAbove, hba, hab]
        · simp [stableRankFactor, Profile.RanksAbove,
            Preference.ranksAbove, hba, hab]
    _ = (∑ b : C, if a < b then p b else 0) + t * p a := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _hb hba
        simp [hba]
      · simp

private theorem suffixMass_eq_strictSuffix_add
    {C : Type v} [Fintype C] [LinearOrder C]
    (p : C -> Real) (a : C) :
    suffixMassOn Finset.univ p a =
      strictSuffixMassOn Finset.univ p a + p a := by
  classical
  unfold suffixMassOn strictSuffixMassOn
  calc
    (∑ b : C, if a <= b then p b else 0) =
        ∑ b : C, (
          (if a < b then p b else 0) +
            (if b = a then p a else 0)) := by
      apply Finset.sum_congr rfl
      intro b _hb
      rcases lt_trichotomy a b with hab | hab | hba
      · simp [hab, hab.le, ne_of_gt hab]
      · subst b
        simp
      · have hnle : ¬a <= b := not_le_of_gt hba
        have hnlt : ¬a < b := not_lt_of_ge hba.le
        have hne : b ≠ a := hba.ne
        simp [hnle, hnlt, hne]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _hb hba
        simp [hba]
      · simp

/-- Each candidate's diagonal contribution is one telescoping increment in
the voter's order. -/
theorem diagonalAttackAtVoter_increment
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V) (a : C)
    (p : C -> Real) :
    p a * vectorStableAttackAtVoter sigma k voter a p =
      ((@suffixMassOn C (sigma voter) Finset.univ p a) ^ (k + 1) -
        (@strictSuffixMassOn C (sigma voter) Finset.univ p a) ^ (k + 1)) /
          (k + 1 : Nat) := by
  classical
  letI : LinearOrder C := sigma voter
  let A : Real := strictSuffixMassOn Finset.univ p a
  rw [vectorStableAttackAtVoter_eq_integral]
  simp_rw [stableRankMass_eq_strictSuffix_add]
  change p a * (∫ t : Real in 0..1, (A + t * p a) ^ k) = _
  have hfun : (fun t : Real => (A + t * p a) ^ k) =
      (fun t : Real => (A + p a * t) ^ k) := by
    funext t
    rw [mul_comm t]
  rw [hfun]
  change p a • (∫ t : Real in 0..1, (A + p a * t) ^ k) = _
  calc
    p a • (∫ t : Real in 0..1, (A + p a * t) ^ k) =
        ∫ x : Real in A + p a * 0..A + p a * 1, x ^ k :=
      intervalIntegral.smul_integral_comp_add_mul
        (f := fun x : Real => x ^ k) (p a) A
    _ = _ := by
      simp only [mul_zero, add_zero, mul_one]
      rw [integral_pow]
      rw [suffixMass_eq_strictSuffix_add]
      simp [A, Nat.cast_add, Nat.cast_one]

/-- The diagonal payoff for one voter is exactly `1/(k+1)`. -/
theorem diagonalAttackAtVoter
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (k : Nat) (voter : V)
    (p : stdSimplex Real C) :
    (∑ a : C, p a * vectorStableAttackAtVoter sigma k voter a p) =
      1 / (k + 1 : Nat) := by
  classical
  letI : LinearOrder C := sigma voter
  simp_rw [diagonalAttackAtVoter_increment]
  rw [← Finset.sum_div]
  rw [sum_suffix_pow_sub]
  rw [stdSimplex.sum_eq_one]
  simp

/-- Averaging the one-voter diagonal identity preserves its exact value. -/
theorem diagonalStableAttack
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (p : stdSimplex Real C) :
    (∑ a : C, p a * vectorStableAttack sigma k a p) =
      1 / (k + 1 : Nat) := by
  classical
  unfold vectorStableAttack finiteAverage
  calc
    (∑ a : C, p a *
        ((∑ voter : V,
          vectorStableAttackAtVoter sigma k voter a p) /
            (Fintype.card V : Real))) =
        (∑ voter : V, ∑ a : C,
          p a * vectorStableAttackAtVoter sigma k voter a p) /
            (Fintype.card V : Real) := by
      simp_rw [← mul_div_assoc, Finset.mul_sum]
      rw [← Finset.sum_div, Finset.sum_comm]
    _ = _ := by
      simp_rw [diagonalAttackAtVoter]
      simp [Fintype.card_ne_zero]

/-- The minimax payoff: the attacker mixes pure attacking candidates, while
the defender supplies the lottery used for the `k` independent opponents. -/
def stableMinimaxPayoff {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (k : Nat)
    (defender attacker : C -> Real) : Real :=
  ∑ a : C, attacker a * vectorStableAttack sigma k a defender

theorem stableMinimaxPayoff_diagonal
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (p : stdSimplex Real C) :
    stableMinimaxPayoff sigma k p p = 1 / (k + 1 : Nat) := by
  exact diagonalStableAttack sigma k p

@[simp]
theorem stableMinimaxPayoff_pure_attacker
    {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [DecidableEq C]
    (sigma : Profile V C) (k : Nat) (p : C -> Real) (a : C) :
    stableMinimaxPayoff sigma k p (Pi.single a 1) =
      vectorStableAttack sigma k a p := by
  classical
  unfold stableMinimaxPayoff
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _hb hba
    simp [hba]
  · simp

/-- Linearity of the minimax payoff in the attacking lottery. -/
def stablePayoffAttackerLinear {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (k : Nat)
    (defender : C -> Real) : (C → Real) →ₗ[Real] Real where
  toFun attacker := stableMinimaxPayoff sigma k defender attacker
  map_add' p q := by
    unfold stableMinimaxPayoff
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r p := by
    unfold stableMinimaxPayoff
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    simp

@[simp]
theorem stablePayoffAttackerLinear_apply
    {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (k : Nat)
    (defender attacker : C -> Real) :
    stablePayoffAttackerLinear sigma k defender attacker =
      stableMinimaxPayoff sigma k defender attacker := rfl

theorem continuous_stableMinimaxPayoff_defender
    {V : Type u} {C : Type v}
    [Fintype V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (attacker : C -> Real) :
    Continuous (fun defender =>
      stableMinimaxPayoff sigma k defender attacker) := by
  unfold stableMinimaxPayoff
  apply continuous_finsetSum
  intro a _ha
  exact (continuous_vectorStableAttack sigma k a).const_mul (attacker a)

theorem continuous_stableMinimaxPayoff_attacker
    {V : Type u} {C : Type v}
    [Fintype V] [Fintype C]
    (sigma : Profile V C) (k : Nat) (defender : C -> Real) :
    Continuous (stableMinimaxPayoff sigma k defender) := by
  exact (stablePayoffAttackerLinear sigma k defender).continuous_of_finiteDimensional

theorem convexOn_stableMinimaxPayoff_defender
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (k : Nat)
    {attacker : C -> Real} (hattacker : attacker ∈ stdSimplex Real C) :
    ConvexOn Real (stdSimplex Real C)
      (fun defender => stableMinimaxPayoff sigma k defender attacker) := by
  have hsum : ConvexOn Real (stdSimplex Real C)
      (fun defender => ∑ a : C,
        attacker a • vectorStableAttack sigma k a defender) :=
    convexOn_finset_sum Finset.univ (stdSimplex Real C)
      (fun a defender => attacker a • vectorStableAttack sigma k a defender)
      (convex_stdSimplex Real C)
      (fun a _ => (convexOn_vectorStableAttack sigma k a).smul
        (hattacker.1 a))
  simpa [stableMinimaxPayoff, smul_eq_mul] using hsum

/-- Sion saddle point for the Stable minimax game. -/
theorem exists_stable_saddle
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (k : Nat) :
    ∃ defender ∈ stdSimplex Real C,
      ∃ attacker ∈ stdSimplex Real C,
        IsSaddlePointOn (stdSimplex Real C) (stdSimplex Real C)
          (stableMinimaxPayoff sigma k) defender attacker := by
  let X : Set (C -> Real) := stdSimplex Real C
  have hne : X.Nonempty := by
    classical
    let c : C := Classical.choice inferInstance
    exact ⟨Pi.single c 1, single_mem_stdSimplex Real c⟩
  have hconv : Convex Real X := convex_stdSimplex Real C
  have hcompact : IsCompact X := isCompact_stdSimplex Real C
  have hlower : ∀ attacker ∈ X,
      LowerSemicontinuousOn
        (fun defender => stableMinimaxPayoff sigma k defender attacker) X := by
    intro attacker _hattacker
    exact (continuous_stableMinimaxPayoff_defender sigma k attacker).continuousOn
      |>.lowerSemicontinuousOn
  have hqconv : ∀ attacker ∈ X,
      QuasiconvexOn Real X
        (fun defender => stableMinimaxPayoff sigma k defender attacker) := by
    intro attacker hattacker
    exact (convexOn_stableMinimaxPayoff_defender sigma k hattacker).quasiconvexOn
  have hupper : ∀ defender ∈ X,
      UpperSemicontinuousOn (stableMinimaxPayoff sigma k defender) X := by
    intro defender _hdefender
    exact (continuous_stableMinimaxPayoff_attacker sigma k defender).continuousOn
      |>.upperSemicontinuousOn
  have hqconc : ∀ defender ∈ X,
      QuasiconcaveOn Real X (stableMinimaxPayoff sigma k defender) := by
    intro defender _hdefender
    exact (stablePayoffAttackerLinear sigma k defender).concaveOn hconv
      |>.quasiconcaveOn
  simpa [X] using
    (Sion.exists_isSaddlePointOn hne hconv hcompact hlower hqconv
      hconv hne hcompact hupper hqconc)

/-- Every finite nonempty election has an exact Stable `k`-lottery.  The
statement also covers `k = 0`. -/
theorem exists_stableLottery
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (k : Nat) :
    ∃ p : Lottery C, IsStableLottery sigma k p := by
  classical
  obtain ⟨defender, hdefender, attacker, hattacker, hsaddle⟩ :=
    exists_stable_saddle sigma k
  let defenderS : stdSimplex Real C := ⟨defender, hdefender⟩
  let attackerS : stdSimplex Real C := ⟨attacker, hattacker⟩
  refine ⟨simplexLottery defenderS, ?_⟩
  intro a
  let pureA : C -> Real := Pi.single a 1
  have hpureA : pureA ∈ stdSimplex Real C := single_mem_stdSimplex Real a
  calc
    stableAttack sigma k a (simplexLottery defenderS) =
        vectorStableAttack sigma k a defender := by
      simpa only [defenderS] using
        (vectorStableAttack_simplex sigma k a defenderS).symm
    _ = stableMinimaxPayoff sigma k defender pureA := by
      simp [pureA]
    _ <= stableMinimaxPayoff sigma k attacker attacker :=
      hsaddle attacker hattacker pureA hpureA
    _ = 1 / (k + 1 : Nat) := by
      simpa [attackerS] using stableMinimaxPayoff_diagonal sigma k attackerS

end

end MetricVoting.Upstream


