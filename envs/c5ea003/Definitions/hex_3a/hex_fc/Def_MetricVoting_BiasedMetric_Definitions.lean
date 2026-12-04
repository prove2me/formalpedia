-- Prove2me | Definitions.hex_3a.hex_fc.Def_MetricVoting_BiasedMetric_Definitions
-- name    : MetricVoting_BiasedMetric_Definitions
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:31:47.925015+00:00
-- url     : https://prove2.me/theorems/3afc0c9d-a9d0-5edd-979f-8e4dc2ad1862
-- title:
--   Finite biased-metric quantities
-- statement:
--   This file formalizes the definitions in `sec:biased-ratio`.  The public
--   quantities `lowerLevelSet`, `preferenceFraction`, `ell`, `voterGap`,
--   `tailFraction`, `biasedNumerator`, and `biasedDenominator` are the formulas in
--   the manuscript.  The auxiliary cutoffs below expose their finite-state nature
--   and are used to prove the Lebesgue-integral bridges.

import Definitions.hex_18.hex_62.Def_MetricVoting_SocialChoice_Basic
import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric
import Definitions.hex_b4.hex_0f.Def_MetricVoting_Stability
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Finite biased-metric quantities

This file formalizes the definitions in `sec:biased-ratio`.  The public
quantities `lowerLevelSet`, `preferenceFraction`, `ell`, `voterGap`,
`tailFraction`, `biasedNumerator`, and `biasedDenominator` are the formulas in
the manuscript.  The auxiliary cutoffs below expose their finite-state nature
and are used to prove the Lebesgue-integral bridges.
-/

set_option autoImplicit false

namespace MetricVoting.BiasedMetric

open scoped BigOperators ENNReal
open MeasureTheory Set

universe u v

/-- A vector in `[0,1]^C` whose minimum is zero and maximum is one.  The
existence fields are the finite-type version of the two extrema conditions. -/
@[ext]
structure NormalizedVector (C : Type v) where
  toFun : C → ℝ
  nonnegative : ∀ c, 0 ≤ toFun c
  le_one : ∀ c, toFun c ≤ 1
  exists_zero : ∃ c, toFun c = 0
  exists_one : ∃ c, toFun c = 1

instance {C : Type v} : CoeFun (NormalizedVector C) (fun _ ↦ C → ℝ) :=
  ⟨NormalizedVector.toFun⟩

@[simp]
theorem NormalizedVector.coe_mk {C : Type v} (f : C → ℝ)
    (h0 h1 h2 h3) :
    ((NormalizedVector.mk f h0 h1 h2 h3 : NormalizedVector C) : C → ℝ) = f :=
  rfl

/-- The lower level set `I_t(x) = {j | x_j ≤ t}`. -/
def lowerLevelSet {C : Type v} (x : NormalizedVector C) (t : ℝ) : Set C :=
  {j | x j ≤ t}

@[simp]
theorem mem_lowerLevelSet {C : Type v} (x : NormalizedVector C) (t : ℝ) (j : C) :
    j ∈ lowerLevelSet x t ↔ x j ≤ t :=
  Iff.rfl

/-- The fraction `s_σ(A ≻ j)` of voters who rank every member of `A`
strictly above `j`. -/
noncomputable def preferenceFraction {V : Type u} {C : Type v}
    [Fintype V] (sigma : Profile V C) (A : Set C) (j : C) : ℝ :=
  by
    classical
    exact finiteAverage fun voter ↦
      if ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j then 1 else 0

@[simp]
theorem preferenceFraction_empty {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] (sigma : Profile V C) (j : C) :
    preferenceFraction sigma ∅ j = 1 := by
  classical
  simp [preferenceFraction, finiteAverage]

theorem preferenceFraction_eq_zero_of_mem {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] (sigma : Profile V C) (A : Set C) (j : C)
    (hj : j ∈ A) : preferenceFraction sigma A j = 0 := by
  classical
  unfold preferenceFraction finiteAverage
  have hz : ∀ voter : V,
      (if ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j then (1 : ℝ) else 0) = 0 := by
    intro voter
    by_cases h : ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j
    · exact False.elim ((Preference.ranksAbove_irrefl (sigma voter) j) (h j hj))
    · simp [h]
  simp_rw [hz]
  simp

theorem preferenceFraction_nonnegative {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] (sigma : Profile V C) (A : Set C) (j : C) :
    0 ≤ preferenceFraction sigma A j := by
  classical
  unfold preferenceFraction
  exact (finiteAverage_mem_Icc
    (fun voter ↦ if ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j then 1 else 0)
    Fintype.card_pos (fun voter ↦ by
      change (if ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j then (1 : ℝ) else 0) ∈
        Set.Icc 0 1
      by_cases h : ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j
      · rw [if_pos h]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [if_neg h]
        exact ⟨le_rfl, zero_le_one⟩)).1

theorem preferenceFraction_le_one {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] (sigma : Profile V C) (A : Set C) (j : C) :
    preferenceFraction sigma A j ≤ 1 := by
  classical
  unfold preferenceFraction
  exact (finiteAverage_mem_Icc
    (fun voter ↦ if ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j then 1 else 0)
    Fintype.card_pos (fun voter ↦ by
      change (if ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j then (1 : ℝ) else 0) ∈
        Set.Icc 0 1
      by_cases h : ∀ a, a ∈ A → Profile.RanksAbove sigma voter a j
      · rw [if_pos h]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [if_neg h]
        exact ⟨le_rfl, zero_le_one⟩)).2

/-- The manuscript's threshold numerator integrand
`ℓ_{σ,p,x}(t)`. -/
noncomputable def ell {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (p : Lottery C)
    (x : NormalizedVector C) (t : ℝ) : ℝ :=
  by
    classical
    exact ∑ j : C,
      if j ∈ lowerLevelSet x t then 0
      else preferenceFraction sigma (lowerLevelSet x t) j * Lottery.realMass p j

theorem ell_nonnegative {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) (t : ℝ) :
    0 ≤ ell sigma p x t := by
  classical
  exact Finset.sum_nonneg fun j _ ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (preferenceFraction_nonnegative sigma _ j)
        (Lottery.realMass_nonneg p j)

theorem ell_le_one {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) (t : ℝ) :
    ell sigma p x t ≤ 1 := by
  classical
  calc
    ell sigma p x t ≤ ∑ j : C, Lottery.realMass p j := by
      unfold ell
      apply Finset.sum_le_sum
      intro j _hj
      by_cases hmem : j ∈ lowerLevelSet x t
      · rw [if_pos hmem]
        exact Lottery.realMass_nonneg p j
      · rw [if_neg hmem]
        calc
          preferenceFraction sigma (lowerLevelSet x t) j * Lottery.realMass p j ≤
              1 * Lottery.realMass p j :=
            mul_le_mul_of_nonneg_right (preferenceFraction_le_one sigma _ j)
              (Lottery.realMass_nonneg p j)
          _ = Lottery.realMass p j := one_mul _
    _ = 1 := Lottery.sum_realMass_eq_one p

theorem ell_eq_zero_of_one_le {V : Type u} {C : Type v}
    [Fintype V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    {t : ℝ} (ht : 1 ≤ t) : ell sigma p x t = 0 := by
  classical
  simp only [ell]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_pos]
  exact (x.le_one j).trans ht

/-- The positive gap attached to an ordered candidate pair. -/
noncomputable def pairGap {V : Type u} {C : Type v} (sigma : Profile V C)
    (x : NormalizedVector C) (voter : V) (pair : C × C) : ℝ :=
  by
    classical
    exact if Profile.RanksAbove sigma voter pair.1 pair.2 then
      max (x pair.1 - x pair.2) 0
    else 0

theorem pairGap_nonnegative {V : Type u} {C : Type v} (sigma : Profile V C)
    (x : NormalizedVector C) (voter : V) (pair : C × C) :
    0 ≤ pairGap sigma x voter pair := by
  simp only [pairGap]
  split_ifs <;> simp

theorem pairGap_le_one {V : Type u} {C : Type v} (sigma : Profile V C)
    (x : NormalizedVector C) (voter : V) (pair : C × C) :
    pairGap sigma x voter pair ≤ 1 := by
  simp only [pairGap]
  split_ifs
  · exact max_le (by linarith [x.le_one pair.1, x.nonnegative pair.2]) zero_le_one
  · exact zero_le_one

/-- `g_v(x)`, with zero included through the pairwise positive part. -/
noncomputable def voterGap {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (sigma : Profile V C) (x : NormalizedVector C)
    (voter : V) : ℝ :=
  (Finset.univ.product Finset.univ).sup'
    (Finset.univ_nonempty.product Finset.univ_nonempty)
    (pairGap sigma x voter)

theorem pairGap_le_voterGap {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (sigma : Profile V C) (x : NormalizedVector C)
    (voter : V) (a b : C) :
    pairGap sigma x voter (a, b) ≤ voterGap sigma x voter := by
  apply Finset.le_sup'
  simp

theorem voterGap_nonnegative {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (sigma : Profile V C) (x : NormalizedVector C)
    (voter : V) : 0 ≤ voterGap sigma x voter := by
  classical
  let c : C := Classical.choice inferInstance
  exact (pairGap_nonnegative sigma x voter (c, c)).trans
    (pairGap_le_voterGap sigma x voter c c)

theorem voterGap_le_one {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (sigma : Profile V C) (x : NormalizedVector C)
    (voter : V) : voterGap sigma x voter ≤ 1 := by
  unfold voterGap
  rw [Finset.sup'_le_iff]
  intro pair _
  exact pairGap_le_one sigma x voter pair

theorem exists_pair_eq_voterGap {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (sigma : Profile V C) (x : NormalizedVector C)
    (voter : V) :
    ∃ a b : C, voterGap sigma x voter = pairGap sigma x voter (a, b) := by
  unfold voterGap
  obtain ⟨pair, _hpair, hgap⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty.product Finset.univ_nonempty) (pairGap sigma x voter)
  exact ⟨pair.1, pair.2, hgap⟩

/-- The tail fraction `r_{σ,x}(t)`. -/
noncomputable def tailFraction {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (t : ℝ) : ℝ :=
  by
    classical
    exact finiteAverage fun voter ↦ if t < voterGap sigma x voter then 1 else 0

theorem tailFraction_nonnegative {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (t : ℝ) :
    0 ≤ tailFraction sigma x t := by
  unfold tailFraction
  exact (finiteAverage_mem_Icc _ Fintype.card_pos
    (fun voter ↦ by split_ifs <;> simp)).1

theorem tailFraction_le_one {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (t : ℝ) :
    tailFraction sigma x t ≤ 1 := by
  unfold tailFraction
  exact (finiteAverage_mem_Icc _ Fintype.card_pos
    (fun voter ↦ by split_ifs <;> simp)).2

theorem tailFraction_eq_zero_of_one_le {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) {t : ℝ} (ht : 1 ≤ t) :
    tailFraction sigma x t = 0 := by
  classical
  unfold tailFraction finiteAverage
  simp only [not_lt.mpr ((voterGap_le_one sigma x _).trans ht), ↓reduceIte,
    Finset.sum_const_zero, zero_div]

/-- Public Lebesgue-integral definition of `L_σ(p;x)`. -/
noncomputable def biasedNumerator {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (p : Lottery C)
    (x : NormalizedVector C) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), ell sigma p x t

/-- Public Lebesgue-integral definition of `R_σ(x)`. -/
noncomputable def biasedDenominator {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), tailFraction sigma x t

/-- The fixed-vector biased-metric ratio, with the manuscript's extended
zero-denominator convention supplied by `extendedRatio`. -/
noncomputable def fixedVectorLambda {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) : ENNReal :=
  extendedRatio (biasedNumerator sigma p x) (biasedDenominator sigma x)

/-- Supremum of the fixed-vector values.  For a singleton candidate type the
normalized-vector type is empty, so this definition automatically gives zero. -/
noncomputable def lambda {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) : ENNReal :=
  ⨆ x : NormalizedVector C, fixedVectorLambda sigma p x

/-- Support-normalized vectors for a lottery.  Because every coordinate is at
most one, this existential form is equivalent to `max_{c ∈ Supp(p)} x_c = 1`. -/
def SupportNormalized {C : Type v} (p : Lottery C) : Set (NormalizedVector C) :=
  {x | ∃ c, 0 < p c ∧ x c = 1}

/-- Support-normalized vectors for the uniform lottery induced by a nonempty
ordered list. -/
def ListSupportNormalized {K : ℕ} {C : Type v} (L : KList K C) (hK : 0 < K) :
    Set (NormalizedVector C) :=
  SupportNormalized (KList.toLottery L hK)

theorem mem_ListSupportNormalized_iff {K : ℕ} {C : Type v} [Fintype C]
    (L : KList K C) (hK : 0 < K) (x : NormalizedVector C) :
    x ∈ ListSupportNormalized L hK ↔ ∃ i : Fin K, x (L i) = 1 := by
  classical
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  simp only [ListSupportNormalized, SupportNormalized, Set.mem_setOf_eq,
    PMF.apply_pos_iff, KList.toLottery, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨c, ⟨i, _hi, hLic⟩, hxc⟩
    exact ⟨i, hLic ▸ hxc⟩
  · rintro ⟨i, hxi⟩
    refine ⟨L i, ⟨i, ?_, rfl⟩, hxi⟩
    rw [← PMF.apply_pos_iff, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (by simp)

/-! ## Finite threshold and integral bridges -/

/-- Integrating a nonnegative strict-tail indicator over the nonnegative real
axis gives its cutoff. -/
theorem integral_Ici_tailIndicator {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Set.Ici (0 : ℝ), if t < a then (1 : ℝ) else 0) = a := by
  have hfun : (fun t : ℝ ↦ if t < a then (1 : ℝ) else 0) =
      (Set.Iio a).indicator (fun _ ↦ (1 : ℝ)) := by
    funext t
    by_cases ht : t < a <;> simp [ht]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Iio]
  rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
  have hinter : Set.Iio a ∩ Set.Ici (0 : ℝ) = Set.Ico 0 a := by
    ext t
    simp [and_comm]
  rw [hinter]
  simp [ha]

theorem integrableOn_Ici_tailIndicator {a : ℝ} (_ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ if t < a then (1 : ℝ) else 0) (Set.Ici 0) := by
  have hcompact : Integrable ((Set.Ico 0 a).indicator (fun _ : ℝ ↦ (1 : ℝ))) :=
    (integrableOn_const (s := Set.Ico (0 : ℝ) a) measure_Ico_lt_top.ne).integrable_indicator
      measurableSet_Ico
  apply hcompact.integrableOn.congr_fun
  · intro t ht
    by_cases hta : t < a
    · have hmem : t ∈ Set.Ico (0 : ℝ) a := ⟨ht, hta⟩
      simp [hta, Set.indicator_of_mem hmem]
    · have hnotmem : t ∉ Set.Ico (0 : ℝ) a := by simp [hta]
      simp [hta]
  · exact measurableSet_Ici

/-- The denominator integrand is measurable. -/
theorem measurable_tailFraction {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) :
    Measurable (tailFraction sigma x) := by
  classical
  unfold tailFraction finiteAverage
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro voter _hv
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- The denominator integrand is integrable on the nonnegative real axis. -/
theorem integrableOn_tailFraction_Ici {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) :
    IntegrableOn (tailFraction sigma x) (Set.Ici (0 : ℝ)) := by
  classical
  unfold tailFraction finiteAverage
  apply Integrable.div_const
  exact integrable_finsetSum Finset.univ fun voter _hv ↦
    integrableOn_Ici_tailIndicator (voterGap_nonnegative sigma x voter)

/-- The displayed finite-average identity
`R_σ(x) = (1/n) ∑_v g_v(x)`. -/
theorem biasedDenominator_eq_finiteAverage_voterGap {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) :
    biasedDenominator sigma x = finiteAverage (voterGap sigma x) := by
  classical
  unfold biasedDenominator tailFraction finiteAverage
  rw [MeasureTheory.integral_div]
  rw [MeasureTheory.integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro voter _hv
    exact integral_Ici_tailIndicator (voterGap_nonnegative sigma x voter)
  · intro voter _hv
    exact integrableOn_Ici_tailIndicator (voterGap_nonnegative sigma x voter)

theorem biasedDenominator_nonnegative {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) :
    0 ≤ biasedDenominator sigma x := by
  rw [biasedDenominator_eq_finiteAverage_voterGap]
  exact (finiteAverage_mem_Icc (voterGap sigma x) Fintype.card_pos
    (fun voter ↦ ⟨voterGap_nonnegative sigma x voter, voterGap_le_one sigma x voter⟩)).1

theorem biasedDenominator_le_one {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) :
    biasedDenominator sigma x ≤ 1 := by
  rw [biasedDenominator_eq_finiteAverage_voterGap]
  exact (finiteAverage_mem_Icc (voterGap sigma x) Fintype.card_pos
    (fun voter ↦ ⟨voterGap_nonnegative sigma x voter, voterGap_le_one sigma x voter⟩)).2

/-- Candidates that voter `v` does not rank strictly above `j`.  This set is
nonempty because it contains `j`, and its `x`-minimum is a candidate-coordinate
breakpoint for the numerator integrand. -/
noncomputable def badCandidates {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (j : C) : Finset C := by
  classical
  exact Finset.univ.filter fun a ↦ ¬Profile.RanksAbove sigma voter a j

theorem mem_badCandidates_iff {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (j a : C) :
    a ∈ badCandidates sigma voter j ↔ ¬Profile.RanksAbove sigma voter a j := by
  classical
  simp [badCandidates]

theorem self_mem_badCandidates {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (j : C) :
    j ∈ badCandidates sigma voter j := by
  rw [mem_badCandidates_iff]
  exact Preference.ranksAbove_irrefl (sigma voter) j

theorem badCandidates_nonempty {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (voter : V) (j : C) :
    (badCandidates sigma voter j).Nonempty :=
  ⟨j, self_mem_badCandidates sigma voter j⟩

/-- The first candidate-coordinate breakpoint at which voter `v` ceases to
rank the whole lower level set above `j`. -/
noncomputable def ellCutoff {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (j : C) : ℝ :=
  (badCandidates sigma voter j).inf' (badCandidates_nonempty sigma voter j) x

theorem ellCutoff_nonnegative {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (j : C) :
    0 ≤ ellCutoff sigma x voter j := by
  unfold ellCutoff
  apply Finset.le_inf'
  intro a _ha
  exact x.nonnegative a

theorem ellCutoff_le_one {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (j : C) :
    ellCutoff sigma x voter j ≤ 1 := by
  unfold ellCutoff
  exact (Finset.inf'_le x (self_mem_badCandidates sigma voter j)).trans (x.le_one j)

theorem exists_badCandidate_eq_ellCutoff {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (j : C) :
    ∃ a ∈ badCandidates sigma voter j, ellCutoff sigma x voter j = x a := by
  unfold ellCutoff
  exact Finset.exists_mem_eq_inf' (badCandidates_nonempty sigma voter j) x

theorem all_lower_ranked_iff_lt_ellCutoff {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (x : NormalizedVector C) (voter : V) (j : C) (t : ℝ) :
    (∀ a, a ∈ lowerLevelSet x t → Profile.RanksAbove sigma voter a j) ↔
      t < ellCutoff sigma x voter j := by
  classical
  rw [ellCutoff, Finset.lt_inf'_iff]
  constructor
  · intro h a ha
    rw [mem_badCandidates_iff] at ha
    by_contra hnot
    exact ha (h a (le_of_not_gt hnot))
  · intro h a ha
    by_contra hnot
    have habad : a ∈ badCandidates sigma voter j :=
      (mem_badCandidates_iff sigma voter j a).2 hnot
    exact (not_lt_of_ge ha) (h a habad)

/-- Finite threshold-sum form of `ℓ`.  Every cutoff on the right is the value
of a candidate coordinate, namely the minimum on `badCandidates`. -/
theorem ell_eq_finiteAverage_cutoffs {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) (t : ℝ) :
    ell sigma p x t =
      finiteAverage fun voter ↦
        ∑ j : C, Lottery.realMass p j *
          (if t < ellCutoff sigma x voter j then (1 : ℝ) else 0) := by
  classical
  have hdrop : ∀ j : C,
      (if j ∈ lowerLevelSet x t then 0
       else preferenceFraction sigma (lowerLevelSet x t) j * Lottery.realMass p j) =
        preferenceFraction sigma (lowerLevelSet x t) j * Lottery.realMass p j := by
    intro j
    by_cases hj : j ∈ lowerLevelSet x t
    · rw [if_pos hj, preferenceFraction_eq_zero_of_mem sigma _ j hj, zero_mul]
    · rw [if_neg hj]
  unfold ell
  simp_rw [hdrop]
  unfold preferenceFraction finiteAverage
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro voter _hv
  apply Finset.sum_congr rfl
  intro j _hj
  rw [mul_comm (Lottery.realMass p j)]
  congr 1
  rw [all_lower_ranked_iff_lt_ellCutoff sigma x voter j t]

/-- The finite threshold sum computing the numerator integral. -/
noncomputable def finiteBiasedNumerator {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (p : Lottery C)
    (x : NormalizedVector C) : ℝ :=
  finiteAverage fun voter ↦
    ∑ j : C, Lottery.realMass p j * ellCutoff sigma x voter j

theorem measurable_ell {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    Measurable (ell sigma p x) := by
  classical
  have hfun : ell sigma p x = fun t ↦
      finiteAverage fun voter ↦
        ∑ j : C, Lottery.realMass p j *
          (if t < ellCutoff sigma x voter j then (1 : ℝ) else 0) := by
    funext t
    exact ell_eq_finiteAverage_cutoffs sigma p x t
  rw [hfun]
  unfold finiteAverage
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro voter _hv
  apply Finset.measurable_sum
  intro j _hj
  apply Measurable.const_mul
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem integrableOn_ell_Ici {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    IntegrableOn (ell sigma p x) (Set.Ici (0 : ℝ)) := by
  classical
  have hfun : ell sigma p x = fun t ↦
      finiteAverage fun voter ↦
        ∑ j : C, Lottery.realMass p j *
          (if t < ellCutoff sigma x voter j then (1 : ℝ) else 0) := by
    funext t
    exact ell_eq_finiteAverage_cutoffs sigma p x t
  rw [hfun]
  unfold finiteAverage
  apply Integrable.div_const
  apply integrable_finsetSum Finset.univ
  intro voter _hv
  apply integrable_finsetSum Finset.univ
  intro j _hj
  exact (integrableOn_Ici_tailIndicator (ellCutoff_nonnegative sigma x voter j)).const_mul
    (Lottery.realMass p j)

/-- The public Lebesgue numerator equals its finite candidate-coordinate
threshold sum. -/
theorem biasedNumerator_eq_finiteThresholdSum {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    biasedNumerator sigma p x = finiteBiasedNumerator sigma p x := by
  classical
  unfold biasedNumerator finiteBiasedNumerator
  have hfun : ell sigma p x = fun t ↦
      finiteAverage fun voter ↦
        ∑ j : C, Lottery.realMass p j *
          (if t < ellCutoff sigma x voter j then (1 : ℝ) else 0) := by
    funext t
    exact ell_eq_finiteAverage_cutoffs sigma p x t
  rw [hfun]
  unfold finiteAverage
  rw [MeasureTheory.integral_div]
  rw [MeasureTheory.integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro voter _hv
    rw [MeasureTheory.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _hj
      rw [MeasureTheory.integral_const_mul]
      rw [integral_Ici_tailIndicator (ellCutoff_nonnegative sigma x voter j)]
    · intro j _hj
      exact (integrableOn_Ici_tailIndicator
        (ellCutoff_nonnegative sigma x voter j)).const_mul (Lottery.realMass p j)
  · intro voter _hv
    apply integrable_finsetSum Finset.univ
    intro j _hj
    exact (integrableOn_Ici_tailIndicator
      (ellCutoff_nonnegative sigma x voter j)).const_mul (Lottery.realMass p j)

theorem biasedNumerator_nonnegative {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    0 ≤ biasedNumerator sigma p x := by
  rw [biasedNumerator_eq_finiteThresholdSum]
  unfold finiteBiasedNumerator
  exact div_nonneg
    (Finset.sum_nonneg fun voter _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Lottery.realMass_nonneg p j) (ellCutoff_nonnegative sigma x voter j))
    (Nat.cast_nonneg _)

theorem biasedNumerator_le_one {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    biasedNumerator sigma p x ≤ 1 := by
  rw [biasedNumerator_eq_finiteThresholdSum]
  unfold finiteBiasedNumerator
  exact (finiteAverage_mem_Icc _ Fintype.card_pos (fun voter ↦ by
    constructor
    · exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Lottery.realMass_nonneg p j) (ellCutoff_nonnegative sigma x voter j)
    · calc
        (∑ j : C, Lottery.realMass p j * ellCutoff sigma x voter j) ≤
            ∑ j : C, Lottery.realMass p j * 1 := by
          apply Finset.sum_le_sum
          intro j _hj
          exact mul_le_mul_of_nonneg_left (ellCutoff_le_one sigma x voter j)
            (Lottery.realMass_nonneg p j)
        _ = 1 := by simpa using Lottery.sum_realMass_eq_one p)).2

/-- The numerator integrand extended by zero to negative thresholds. -/
noncomputable def nonnegativeEll {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (p : Lottery C)
    (x : NormalizedVector C) : ℝ → ℝ :=
  (Set.Ici (0 : ℝ)).indicator (ell sigma p x)

/-- The denominator integrand extended by zero to negative thresholds. -/
noncomputable def nonnegativeTailFraction {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) : ℝ → ℝ :=
  (Set.Ici (0 : ℝ)).indicator (tailFraction sigma x)

/-- The numerator integrand is nonnegative, integrable, and supported on
`[0,1]` once its natural nonnegative domain is extended by zero. -/
theorem nonnegativeEll_unitIntervalIntegrand {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    UnitIntervalIntegrand (nonnegativeEll sigma p x) where
  nonnegative := by
    intro t
    classical
    by_cases ht : t ∈ Set.Ici (0 : ℝ)
    · simp only [nonnegativeEll, Set.indicator_of_mem ht]
      exact ell_nonnegative sigma p x t
    · simp [nonnegativeEll, Set.indicator_of_notMem ht]
  integrable := by
    exact (integrableOn_ell_Ici sigma p x).integrable_indicator measurableSet_Ici
  eq_zero_of_not_mem := by
    intro t ht
    classical
    by_cases hnonneg : t ∈ Set.Ici (0 : ℝ)
    · have hone : 1 ≤ t := by
        have : ¬t ≤ 1 := fun h ↦ ht ⟨hnonneg, h⟩
        exact le_of_not_ge this
      simp only [nonnegativeEll, Set.indicator_of_mem hnonneg]
      exact ell_eq_zero_of_one_le sigma p x hone
    · simp [nonnegativeEll, Set.indicator_of_notMem hnonneg]

/-- The denominator integrand has the same `[0,1]` support and integrability
properties. -/
theorem nonnegativeTailFraction_unitIntervalIntegrand {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) :
    UnitIntervalIntegrand (nonnegativeTailFraction sigma x) where
  nonnegative := by
    intro t
    classical
    by_cases ht : t ∈ Set.Ici (0 : ℝ)
    · simp only [nonnegativeTailFraction, Set.indicator_of_mem ht]
      exact tailFraction_nonnegative sigma x t
    · simp [nonnegativeTailFraction, Set.indicator_of_notMem ht]
  integrable := by
    exact (integrableOn_tailFraction_Ici sigma x).integrable_indicator measurableSet_Ici
  eq_zero_of_not_mem := by
    intro t ht
    classical
    by_cases hnonneg : t ∈ Set.Ici (0 : ℝ)
    · have hone : 1 ≤ t := by
        have : ¬t ≤ 1 := fun h ↦ ht ⟨hnonneg, h⟩
        exact le_of_not_ge this
      simp only [nonnegativeTailFraction, Set.indicator_of_mem hnonneg]
      exact tailFraction_eq_zero_of_one_le sigma x hone
    · simp [nonnegativeTailFraction, Set.indicator_of_notMem hnonneg]

theorem integral_nonnegativeEll_eq_biasedNumerator {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    (∫ t, nonnegativeEll sigma p x t) = biasedNumerator sigma p x := by
  rw [nonnegativeEll, MeasureTheory.integral_indicator measurableSet_Ici]
  rfl

theorem integral_nonnegativeTailFraction_eq_biasedDenominator {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) :
    (∫ t, nonnegativeTailFraction sigma x t) = biasedDenominator sigma x := by
  rw [nonnegativeTailFraction, MeasureTheory.integral_indicator measurableSet_Ici]
  rfl

@[simp]
theorem fixedVectorLambda_zero_zero {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (hL : biasedNumerator sigma p x = 0) (hR : biasedDenominator sigma x = 0) :
    fixedVectorLambda sigma p x = 0 := by
  simp [fixedVectorLambda, hL, hR, extendedRatio_zero_zero]

theorem fixedVectorLambda_eq_top {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (hL : 0 < biasedNumerator sigma p x) (hR : biasedDenominator sigma x = 0) :
    fixedVectorLambda sigma p x = ⊤ := by
  rw [fixedVectorLambda, hR]
  exact extendedRatio_pos_zero hL

theorem fixedVectorLambda_of_pos_denominator {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (hR : 0 < biasedDenominator sigma x) :
    fixedVectorLambda sigma p x =
      ENNReal.ofReal (biasedNumerator sigma p x / biasedDenominator sigma x) := by
  unfold fixedVectorLambda
  exact extendedRatio_of_pos_denominator hR

/-- Biased-metric value of a nonempty ordered list. -/
noncomputable def listLambda {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 0 < K) : ENNReal :=
  lambda sigma (KList.toLottery L hK)

/-- Supremum restricted to vectors normalized on the lottery support. -/
noncomputable def supportNormalizedLambda {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) : ENNReal :=
  ⨆ x : SupportNormalized p, fixedVectorLambda sigma p x.1

/-- List-specialized support-normalized supremum. -/
noncomputable def listSupportNormalizedLambda {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 0 < K) : ENNReal :=
  supportNormalizedLambda sigma (KList.toLottery L hK)

end MetricVoting.BiasedMetric


