-- Prove2me | Definitions.hex_df.hex_2c.Def_MetricVoting_Upstream_RegularStable
-- name    : MetricVoting_Upstream_RegularStable
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:07:25.083547+00:00
-- url     : https://prove2.me/theorems/df2c045a-95f5-5f31-99c4-7024d17b65b3
-- title:
--   Stable lotteries on regular profiles
-- statement:
--   This file fixes the Appendix-B parameters `k = 11`, `epsilon = 1/11`, and
--   `theta = 1/2 + L/9`, where `L = log(11/4)/11`.  The scalar covering
--   inequality needed by the regular-profile argument is proved with exact
--   rational arithmetic.  Splitting the possible set mass at `919/1000` and
--   `19/20` avoids any unverified numerical root computation.

import Definitions.hex_c7.hex_bb.Def_MetricVoting_Upstream_Stable
import Definitions.hex_a4.hex_1c.Def_MetricVoting_Upstream_ThresholdPruning
import Definitions.hex_42.hex_75.Def_MetricVoting_BiasedMetric_CharacterizationProof
import Definitions.hex_ba.hex_a7.Def_MetricVoting_Numerics

/-!
# Stable lotteries on regular profiles

This file fixes the Appendix-B parameters `k = 11`, `epsilon = 1/11`, and
`theta = 1/2 + L/9`, where `L = log(11/4)/11`.  The scalar covering
inequality needed by the regular-profile argument is proved with exact
rational arithmetic.  Splitting the possible set mass at `919/1000` and
`19/20` avoids any unverified numerical root computation.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- Threshold used by the fixed bounded-randomness construction. -/
def boundedStableTheta : Real :=
  1 / 2 + boundedRandomnessL / 9

/-- Upper bound on the regular-profile excess ratio. -/
def boundedStableLambda : Real :=
  1 - boundedRandomnessL / 2 + boundedRandomnessL ^ 2 / 2

/-- The Stable right-hand side `1/(k+1)+epsilon` at `k=11`,
`epsilon=1/11`. -/
def boundedStableAttackBudget : Real := 23 / 132

theorem boundedStableTheta_pos : 0 < boundedStableTheta := by
  have hL := boundedRandomnessL_mem
  unfold boundedStableTheta
  norm_num at hL ⊢
  linarith

theorem boundedStableTheta_le_one : boundedStableTheta ≤ 1 := by
  have hL := boundedRandomnessL_mem
  unfold boundedStableTheta
  norm_num at hL ⊢
  linarith

theorem boundedStableTheta_le_thirteen_twenty_five :
    boundedStableTheta ≤ 13 / 25 := by
  have hL := boundedRandomnessL_mem
  unfold boundedStableTheta
  norm_num at hL ⊢
  linarith

theorem boundedStableLambda_nonneg : 0 ≤ boundedStableLambda := by
  have hL := boundedRandomnessL_mem
  unfold boundedStableLambda
  norm_num at hL ⊢
  nlinarith [sq_nonneg boundedRandomnessL]

theorem nineteen_twenty_le_boundedStableLambda :
    (19 : Real) / 20 ≤ boundedStableLambda := by
  have hL := boundedRandomnessL_mem
  unfold boundedStableLambda
  norm_num at hL ⊢
  nlinarith [sq_nonneg boundedRandomnessL]

/-- The constant branch covers every set mass up to `919/1000`. -/
theorem boundedStable_first_branch :
    (919 : Real) / 1000 ≤
      boundedStableLambda / boundedStableTheta *
        (1 - boundedStableTheta) := by
  let lo : Real := 101 / 1100
  let hi : Real := 23 / 250
  have hL : boundedRandomnessL ∈ Set.Ioo lo hi := boundedRandomnessL_mem
  have hlo0 : 0 ≤ lo := by norm_num [lo]
  have hL0 : 0 ≤ boundedRandomnessL := hlo0.trans hL.1.le
  have hsq : lo ^ 2 ≤ boundedRandomnessL ^ 2 :=
    pow_le_pow_left₀ hlo0 hL.1.le 2
  have htheta : boundedStableTheta ≤ (574 : Real) / 1125 := by
    unfold boundedStableTheta
    dsimp [hi] at hL
    norm_num at hL ⊢
    linarith
  have hcomp : (551 : Real) / 1125 ≤ 1 - boundedStableTheta := by
    linarith
  have hlambda :
      (1 : Real) - (23 / 250) / 2 + (101 / 1100) ^ 2 / 2 ≤
        boundedStableLambda := by
    unfold boundedStableLambda
    dsimp [lo, hi] at hL hsq
    norm_num at hL hsq ⊢
    nlinarith
  have hleft :
      (919 : Real) / 1000 * boundedStableTheta ≤
        (919 / 1000) * (574 / 1125) := by
    exact mul_le_mul_of_nonneg_left htheta (by norm_num)
  have hright :
      ((1 : Real) - (23 / 250) / 2 + (101 / 1100) ^ 2 / 2) *
          (551 / 1125) ≤
        boundedStableLambda * (1 - boundedStableTheta) := by
    exact mul_le_mul hlambda hcomp (by norm_num) (by
      have := boundedStableLambda_nonneg
      positivity)
  have hmiddle :
      (919 : Real) / 1000 * (574 / 1125) ≤
        ((1 : Real) - (23 / 250) / 2 + (101 / 1100) ^ 2 / 2) *
          (551 / 1125) := by norm_num
  have hcross :
      (919 : Real) / 1000 * boundedStableTheta ≤
        boundedStableLambda * (1 - boundedStableTheta) :=
    hleft.trans (hmiddle.trans hright)
  calc
    (919 : Real) / 1000 ≤
        (boundedStableLambda * (1 - boundedStableTheta)) /
          boundedStableTheta :=
      (le_div_iff₀ boundedStableTheta_pos).2 hcross
    _ = boundedStableLambda / boundedStableTheta *
          (1 - boundedStableTheta) := by ring

theorem boundedStableAttackBudget_nonneg :
    0 ≤ boundedStableAttackBudget := by
  norm_num [boundedStableAttackBudget]

private theorem boundedStable_div_pow_le_of_le
    (z a B : Real) (ha : 0 < a) (haz : a ≤ z)
    (hfixed : boundedStableAttackBudget / a ^ 11 ≤ B) :
    boundedStableAttackBudget / z ^ 11 ≤ B := by
  have hpow : a ^ 11 ≤ z ^ 11 := pow_le_pow_left₀ ha.le haz 11
  have hapos : 0 < a ^ 11 := pow_pos ha 11
  have hdiv : boundedStableAttackBudget / z ^ 11 ≤
      boundedStableAttackBudget / a ^ 11 :=
    div_le_div_of_nonneg_left boundedStableAttackBudget_nonneg hapos hpow
  exact hdiv.trans hfixed

/-- Exact scalar covering inequality used by the regular-profile Stable
argument at the fixed Appendix-B parameters. -/
theorem boundedStable_mass_cover (z : Real) (_hz : 0 < z) (hz_one : z ≤ 1) :
    z ≤ max
      (boundedStableLambda / boundedStableTheta *
        (1 - boundedStableTheta))
      (boundedStableLambda / boundedStableTheta *
        (1 - boundedStableAttackBudget / z ^ 11)) := by
  by_cases hsmall : z ≤ (919 : Real) / 1000
  · exact le_max_of_le_left (hsmall.trans boundedStable_first_branch)
  · have ha : (919 : Real) / 1000 ≤ z := (lt_of_not_ge hsmall).le
    apply le_max_of_le_right
    have htheta0 := boundedStableTheta_pos
    have hlambda := nineteen_twenty_le_boundedStableLambda
    have hlambda0 := boundedStableLambda_nonneg
    have hthetaUpper := boundedStableTheta_le_thirteen_twenty_five
    by_cases hmiddle : z ≤ (19 : Real) / 20
    · have hbudget : boundedStableAttackBudget / z ^ 11 ≤ 9 / 20 :=
        boundedStable_div_pow_le_of_le z (919 / 1000) (9 / 20)
          (by norm_num) ha (by norm_num [boundedStableAttackBudget])
      have hbracket : (11 : Real) / 20 ≤
          1 - boundedStableAttackBudget / z ^ 11 := by linarith
      have hztheta : z * boundedStableTheta ≤
          (19 / 20 : Real) * (13 / 25) :=
        mul_le_mul hmiddle hthetaUpper (by positivity) (by norm_num)
      have hlambdabracket :
          (19 / 20 : Real) * (11 / 20) ≤
            boundedStableLambda *
              (1 - boundedStableAttackBudget / z ^ 11) :=
        mul_le_mul hlambda hbracket (by norm_num) hlambda0
      have hcross : z * boundedStableTheta ≤
          boundedStableLambda *
            (1 - boundedStableAttackBudget / z ^ 11) := by
        calc
          z * boundedStableTheta ≤
              (19 / 20 : Real) * (13 / 25) := hztheta
          _ ≤ (19 / 20 : Real) * (11 / 20) := by norm_num
          _ ≤ boundedStableLambda *
              (1 - boundedStableAttackBudget / z ^ 11) := hlambdabracket
      calc
        z ≤ (boundedStableLambda *
              (1 - boundedStableAttackBudget / z ^ 11)) /
            boundedStableTheta := (le_div_iff₀ htheta0).2 hcross
        _ = boundedStableLambda / boundedStableTheta *
              (1 - boundedStableAttackBudget / z ^ 11) := by ring
    · have hb : (19 : Real) / 20 ≤ z := (lt_of_not_ge hmiddle).le
      have hbudget : boundedStableAttackBudget / z ^ 11 ≤ 31 / 100 :=
        boundedStable_div_pow_le_of_le z (19 / 20) (31 / 100)
          (by norm_num) hb (by norm_num [boundedStableAttackBudget])
      have hbracket : (69 : Real) / 100 ≤
          1 - boundedStableAttackBudget / z ^ 11 := by linarith
      have hztheta : z * boundedStableTheta ≤ (13 : Real) / 25 := by
        calc
          z * boundedStableTheta ≤ 1 * boundedStableTheta :=
            mul_le_mul_of_nonneg_right hz_one htheta0.le
          _ ≤ (13 : Real) / 25 := by simpa using hthetaUpper
      have hlambdabracket : (19 / 20 : Real) * (69 / 100) ≤
          boundedStableLambda *
            (1 - boundedStableAttackBudget / z ^ 11) :=
        mul_le_mul hlambda hbracket (by norm_num) hlambda0
      have hcross : z * boundedStableTheta ≤
          boundedStableLambda *
            (1 - boundedStableAttackBudget / z ^ 11) := by
        calc
          z * boundedStableTheta ≤ (13 : Real) / 25 := hztheta
          _ ≤ (19 / 20 : Real) * (69 / 100) := by norm_num
          _ ≤ boundedStableLambda *
              (1 - boundedStableAttackBudget / z ^ 11) := hlambdabracket
      calc
        z ≤ (boundedStableLambda *
              (1 - boundedStableAttackBudget / z ^ 11)) /
            boundedStableTheta := (le_div_iff₀ htheta0).2 hcross
        _ = boundedStableLambda / boundedStableTheta *
              (1 - boundedStableAttackBudget / z ^ 11) := by ring

/-! ## The regular-profile subset inequality -/

theorem finsetMass_le_one {C : Type v} [Fintype C]
    (p : Lottery C) (J : Finset C) : finsetMass p J ≤ 1 := by
  calc
    finsetMass p J ≤ ∑ c : C, Lottery.realMass p c := by
      unfold finsetMass
      exact Finset.sum_le_univ_sum_of_nonneg fun c ↦
        Lottery.realMass_nonneg p c
    _ = 1 := Lottery.sum_realMass_eq_one p

theorem setDominanceFraction_nonneg
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    (sigma : Profile V C) (a : C) (J : Finset C) :
    0 ≤ setDominanceFraction sigma a J := by
  classical
  unfold setDominanceFraction
  exact (finiteAverage_mem_Icc _ Fintype.card_pos fun voter ↦ by
    constructor <;> split_ifs <;> norm_num).1

/-- Ranking `a` above every member of `J` is contained in the pairwise event
of ranking `a` above any fixed `j ∈ J`. -/
theorem setDominanceFraction_le_pairwiseFraction
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    (sigma : Profile V C) (a j : C) (J : Finset C)
    (hj : j ∈ J) (haj : a ≠ j) :
    setDominanceFraction sigma a J ≤ pairwiseFraction sigma a j := by
  classical
  have hcard : (0 : Real) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  unfold setDominanceFraction pairwiseFraction finiteAverage
  rw [if_neg haj]
  apply (div_le_div_iff_of_pos_right hcard).2
  apply Finset.sum_le_sum
  intro voter _hv
  by_cases hdom : ∀ b ∈ J, Profile.RanksAbove sigma voter a b
  · rw [if_pos hdom]
    simp [pairwiseVote, hdom j hj]
  · rw [if_neg hdom]
    unfold pairwiseVote
    split_ifs <;> norm_num

/-- If `i` belongs to the lower level set, ranking every member of that set
above `j` implies ranking `i` above `j`. -/
theorem preferenceFraction_le_pairwiseFraction_of_mem
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    (sigma : Profile V C) (A : Set C) (i j : C)
    (hi : i ∈ A) (hij : i ≠ j) :
    BiasedMetric.preferenceFraction sigma A j ≤
      pairwiseFraction sigma i j := by
  classical
  have hcard : (0 : Real) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  unfold BiasedMetric.preferenceFraction pairwiseFraction finiteAverage
  rw [if_neg hij]
  apply (div_le_div_iff_of_pos_right hcard).2
  apply Finset.sum_le_sum
  intro voter _hv
  by_cases hall : ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j
  · rw [if_pos hall]
    simp [pairwiseVote, hall i hi]
  · rw [if_neg hall]
    unfold pairwiseVote
    split_ifs <;> norm_num

/-- Candidates strictly above threshold `t` in the normalized coordinate. -/
def upperCoordinateFinset {C : Type v} [Fintype C]
    (x : BiasedMetric.NormalizedVector C) (t : Real) : Finset C :=
  Finset.univ.filter fun j ↦ t < x j

/-- On a regular profile, each summand in the biased numerator integrand is
at most `theta` times its lottery mass. -/
theorem ell_le_boundedStableTheta_mul_finsetMass
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C)
    (hregular : IsThetaRegularOn sigma boundedStableTheta Finset.univ)
    (x : BiasedMetric.NormalizedVector C) (i : C) (hi0 : x i = 0)
    (t : Real) (ht : 0 ≤ t) :
    BiasedMetric.ell sigma p x t ≤
      boundedStableTheta * finsetMass p (upperCoordinateFinset x t) := by
  classical
  calc
    BiasedMetric.ell sigma p x t ≤
        ∑ j : C, if t < x j then
          boundedStableTheta * Lottery.realMass p j else 0 := by
      unfold BiasedMetric.ell
      apply Finset.sum_le_sum
      intro j _hj
      by_cases hjlow : x j ≤ t
      · have hmem : j ∈ BiasedMetric.lowerLevelSet x t := hjlow
        rw [if_pos hmem, if_neg (not_lt_of_ge hjlow)]
      · have hjhigh : t < x j := lt_of_not_ge hjlow
        have hnotmem : j ∉ BiasedMetric.lowerLevelSet x t := hjlow
        rw [if_neg hnotmem, if_pos hjhigh]
        have hiLower : i ∈ BiasedMetric.lowerLevelSet x t := by
          change x i ≤ t
          rw [hi0]
          exact ht
        have hij : i ≠ j := by
          intro h
          subst j
          rw [hi0] at hjhigh
          exact (not_lt_of_ge ht) hjhigh
        have hpref := preferenceFraction_le_pairwiseFraction_of_mem
          sigma (BiasedMetric.lowerLevelSet x t) i j hiLower hij
        have hreg := hregular (Finset.mem_univ i) (Finset.mem_univ j) hij
        exact (mul_le_mul_of_nonneg_right hpref
          (Lottery.realMass_nonneg p j)).trans
            (mul_le_mul_of_nonneg_right hreg.le
              (Lottery.realMass_nonneg p j))
    _ = boundedStableTheta * finsetMass p (upperCoordinateFinset x t) := by
      unfold upperCoordinateFinset finsetMass
      rw [Finset.mul_sum]
      rw [Finset.sum_filter]

/-- If the zero-coordinate reference does not dominate every candidate above
threshold `t`, the same voter has a biased-metric gap strictly larger than
`t`. -/
theorem one_sub_setDominanceFraction_le_tailFraction
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : BiasedMetric.NormalizedVector C)
    (i : C) (hi0 : x i = 0) (t : Real) (ht : 0 ≤ t) :
    1 - setDominanceFraction sigma i (upperCoordinateFinset x t) ≤
      BiasedMetric.tailFraction sigma x t := by
  classical
  have hcard : (0 : Real) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hone : (1 : Real) =
      (∑ _v : V, (1 : Real)) / (Fintype.card V : Real) := by
    simp [Fintype.card_ne_zero]
  unfold setDominanceFraction BiasedMetric.tailFraction finiteAverage
  rw [hone, ← sub_div, ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hcard.le
  apply Finset.sum_le_sum
  intro voter _hv
  by_cases hdom : ∀ b ∈ upperCoordinateFinset x t,
      Profile.RanksAbove sigma voter i b
  · rw [if_pos hdom]
    split_ifs <;> norm_num
  · rw [if_neg hdom]
    obtain ⟨j, hjJ, hnot⟩ := by
      push Not at hdom
      exact hdom
    have hjhigh : t < x j := by
      simpa [upperCoordinateFinset] using hjJ
    have hij : i ≠ j := by
      intro h
      subst j
      rw [hi0] at hjhigh
      exact (not_lt_of_ge ht) hjhigh
    have hji : Profile.RanksAbove sigma voter j i := by
      change (sigma voter).toLT.lt j i
      change ¬(sigma voter).toLT.lt i j at hnot
      letI : LinearOrder C := sigma voter
      exact lt_of_le_of_ne (le_of_not_gt hnot) hij.symm
    have hdiff : t < x j - x i := by
      rw [hi0]
      linarith
    have hdiff0 : 0 ≤ x j - x i := by linarith
    have hpair : t < BiasedMetric.pairGap sigma x voter (j, i) := by
      simp only [BiasedMetric.pairGap, hji, ↓reduceIte,
        max_eq_left hdiff0]
      exact hdiff
    have hgap : t < BiasedMetric.voterGap sigma x voter :=
      hpair.trans_le (BiasedMetric.pairGap_le_voterGap sigma x voter j i)
    rw [if_pos hgap]
    norm_num

/-- The Stable inequality and regularity imply the subset-mass condition
needed by the biased-metric characterization. -/
theorem regularStable_finsetMass_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C)
    (hp : IsRepresentativeApproxStable sigma 11 (1 / 11) p)
    (hregular : IsThetaRegularOn sigma boundedStableTheta Finset.univ)
    (a : C) (J : Finset C) (haJ : a ∉ J) :
    finsetMass p J ≤
      boundedStableLambda / boundedStableTheta *
        (1 - setDominanceFraction sigma a J) := by
  let z : Real := finsetMass p J
  have hz0 : 0 ≤ z := finsetMass_nonneg p J
  change z ≤ boundedStableLambda / boundedStableTheta *
    (1 - setDominanceFraction sigma a J)
  by_cases hz : z = 0
  · rw [hz]
    exact mul_nonneg
      (div_nonneg boundedStableLambda_nonneg boundedStableTheta_pos.le)
      (sub_nonneg.mpr (by
        classical
        unfold setDominanceFraction
        exact (finiteAverage_mem_Icc _ Fintype.card_pos fun voter ↦ by
          constructor <;> split_ifs <;> norm_num).2))
  · have hzpos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
    have hzone : z ≤ 1 := finsetMass_le_one p J
    have hcover := boundedStable_mass_cover z hzpos hzone
    rw [le_max_iff] at hcover
    rcases hcover with hfirst | hsecond
    · have hJnonempty : J.Nonempty := by
        by_contra hJ
        apply hz
        have hJeq : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
        simp [z, hJeq, finsetMass]
      obtain ⟨j, hj⟩ := hJnonempty
      have haj : a ≠ j := fun h ↦ haJ (h ▸ hj)
      have hdomPair :=
        setDominanceFraction_le_pairwiseFraction sigma a j J hj haj
      have hpairTheta : pairwiseFraction sigma a j < boundedStableTheta :=
        hregular (Finset.mem_univ a) (Finset.mem_univ j) haj
      have hcomp : 1 - boundedStableTheta ≤
          1 - setDominanceFraction sigma a J := by linarith
      exact hfirst.trans (mul_le_mul_of_nonneg_left hcomp
        (div_nonneg boundedStableLambda_nonneg boundedStableTheta_pos.le))
    · have hstable := stability_representative_mul
        sigma 11 (1 / 11) p hp a J haJ
      have hstableBudget :
          setDominanceFraction sigma a J * z ^ 11 ≤
            boundedStableAttackBudget := by
        norm_num [boundedStableAttackBudget] at hstable ⊢
        simpa [z] using hstable
      have hzpow : 0 < z ^ 11 := pow_pos hzpos 11
      have hdom : setDominanceFraction sigma a J ≤
          boundedStableAttackBudget / z ^ 11 :=
        (le_div_iff₀ hzpow).2 hstableBudget
      have hcomp : 1 - boundedStableAttackBudget / z ^ 11 ≤
          1 - setDominanceFraction sigma a J := by linarith
      exact hsecond.trans (mul_le_mul_of_nonneg_left hcomp
        (div_nonneg boundedStableLambda_nonneg boundedStableTheta_pos.le))

/-- Pointwise biased-integrand inequality for a representative Stable lottery
on a regular profile. -/
theorem regularStable_ell_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C)
    (hp : IsRepresentativeApproxStable sigma 11 (1 / 11) p)
    (hregular : IsThetaRegularOn sigma boundedStableTheta Finset.univ)
    (x : BiasedMetric.NormalizedVector C) (t : Real) (ht : 0 ≤ t) :
    BiasedMetric.ell sigma p x t ≤
      boundedStableLambda * BiasedMetric.tailFraction sigma x t := by
  classical
  obtain ⟨i, hi0⟩ := x.exists_zero
  let J : Finset C := upperCoordinateFinset x t
  have hiJ : i ∉ J := by
    simp [J, upperCoordinateFinset, hi0, not_lt_of_ge ht]
  have hell := ell_le_boundedStableTheta_mul_finsetMass
    sigma p hregular x i hi0 t ht
  have hmass := regularStable_finsetMass_le
    sigma p hp hregular i J hiJ
  have htail := one_sub_setDominanceFraction_le_tailFraction
    sigma x i hi0 t ht
  calc
    BiasedMetric.ell sigma p x t ≤
        boundedStableTheta * finsetMass p J := by simpa [J] using hell
    _ ≤ boundedStableTheta *
        (boundedStableLambda / boundedStableTheta *
          (1 - setDominanceFraction sigma i J)) :=
      mul_le_mul_of_nonneg_left hmass boundedStableTheta_pos.le
    _ = boundedStableLambda *
        (1 - setDominanceFraction sigma i J) := by
      field_simp [boundedStableTheta_pos.ne']
    _ ≤ boundedStableLambda * BiasedMetric.tailFraction sigma x t :=
      mul_le_mul_of_nonneg_left (by simpa [J] using htail)
        boundedStableLambda_nonneg

/-- Integrating the pointwise regular-Stable inequality gives the exact
cross-multiplied biased-ratio bound. -/
theorem regularStable_biasedNumerator_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C)
    (hp : IsRepresentativeApproxStable sigma 11 (1 / 11) p)
    (hregular : IsThetaRegularOn sigma boundedStableTheta Finset.univ)
    (x : BiasedMetric.NormalizedVector C) :
    BiasedMetric.biasedNumerator sigma p x ≤
      boundedStableLambda * BiasedMetric.biasedDenominator sigma x := by
  unfold BiasedMetric.biasedNumerator BiasedMetric.biasedDenominator
  calc
    (∫ t in Set.Ici (0 : Real), BiasedMetric.ell sigma p x t) ≤
        ∫ t in Set.Ici (0 : Real),
          boundedStableLambda * BiasedMetric.tailFraction sigma x t := by
      exact MeasureTheory.setIntegral_mono_on
        (BiasedMetric.integrableOn_ell_Ici sigma p x)
        ((BiasedMetric.integrableOn_tailFraction_Ici sigma x).const_mul
          boundedStableLambda)
        measurableSet_Ici
        (fun t ht ↦ regularStable_ell_le sigma p hp hregular x t ht)
    _ = boundedStableLambda *
        ∫ t in Set.Ici (0 : Real), BiasedMetric.tailFraction sigma x t := by
      rw [MeasureTheory.integral_const_mul]

/-- A real cross-multiplied numerator bound controls the extended ratio,
including the zero-denominator branch. -/
theorem fixedVectorLambda_le_of_biasedNumerator_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C)
    (x : BiasedMetric.NormalizedVector C) (D : Real)
    (hcross : BiasedMetric.biasedNumerator sigma p x ≤
      D * BiasedMetric.biasedDenominator sigma x) :
    BiasedMetric.fixedVectorLambda sigma p x ≤ ENNReal.ofReal D := by
  by_cases hRzero : BiasedMetric.biasedDenominator sigma x = 0
  · have hLle : BiasedMetric.biasedNumerator sigma p x ≤ 0 := by
      simpa [hRzero] using hcross
    have hLzero : BiasedMetric.biasedNumerator sigma p x = 0 :=
      le_antisymm hLle (BiasedMetric.biasedNumerator_nonnegative sigma p x)
    rw [BiasedMetric.fixedVectorLambda_zero_zero sigma p x hLzero hRzero]
    exact bot_le
  · have hRpos : 0 < BiasedMetric.biasedDenominator sigma x :=
      lt_of_le_of_ne (BiasedMetric.biasedDenominator_nonnegative sigma x)
        (Ne.symm hRzero)
    rw [BiasedMetric.fixedVectorLambda_of_pos_denominator sigma p x hRpos]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hRpos).2 hcross)

/-- Uniform extended-ratio bound for the regular Stable construction. -/
theorem regularStable_lambda_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C)
    (hp : IsRepresentativeApproxStable sigma 11 (1 / 11) p)
    (hregular : IsThetaRegularOn sigma boundedStableTheta Finset.univ) :
    BiasedMetric.lambda sigma p ≤ ENNReal.ofReal boundedStableLambda := by
  unfold BiasedMetric.lambda
  apply iSup_le
  intro x
  exact fixedVectorLambda_le_of_biasedNumerator_le
    sigma p x boundedStableLambda
      (regularStable_biasedNumerator_le sigma p hp hregular x)

theorem regularStable_lambda_ne_top
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C)
    (hp : IsRepresentativeApproxStable sigma 11 (1 / 11) p)
    (hregular : IsThetaRegularOn sigma boundedStableTheta Finset.univ) :
    BiasedMetric.lambda sigma p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (regularStable_lambda_le sigma p hp hregular)

/-- The regular branch has the manuscript's factor
`3 - L + L^2 = 1 + 2 * boundedStableLambda`. -/
theorem one_add_two_boundedStableLambda :
    1 + 2 * boundedStableLambda =
      3 - boundedRandomnessL + boundedRandomnessL ^ 2 := by
  unfold boundedStableLambda
  ring

/-- Real social-cost consequence of the now-proved biased-metric
characterization. -/
theorem regularStable_lotterySocialCost_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C)
    (hp : IsRepresentativeApproxStable sigma 11 (1 / 11) p)
    (hregular : IsThetaRegularOn sigma boundedStableTheta Finset.univ)
    (d : ConsistentPseudoMetric sigma) :
    lotterySocialCost d p ≤
      (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
        optimalSocialCost d := by
  have hlambda := regularStable_lambda_le sigma p hp hregular
  have hfinite := regularStable_lambda_ne_top sigma p hp hregular
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlambda
  rw [ENNReal.toReal_ofReal boundedStableLambda_nonneg] at hreal
  have hcost := BiasedMetric.lotterySocialCost_le_of_characterization
    (BiasedMetric.characterizationAt sigma) p hfinite d
  calc
    lotterySocialCost d p ≤
        (1 + 2 * (BiasedMetric.lambda sigma p).toReal) *
          optimalSocialCost d := hcost
    _ ≤ (1 + 2 * boundedStableLambda) * optimalSocialCost d := by
      exact mul_le_mul_of_nonneg_right (by linarith)
        (optimalSocialCost_nonneg d)
    _ = (3 - boundedRandomnessL + boundedRandomnessL ^ 2) *
        optimalSocialCost d := by rw [one_add_two_boundedStableLambda]

end

end MetricVoting.Upstream


