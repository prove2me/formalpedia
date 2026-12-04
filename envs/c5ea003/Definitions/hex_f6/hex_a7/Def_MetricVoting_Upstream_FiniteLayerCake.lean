-- Prove2me | Definitions.hex_f6.hex_a7.Def_MetricVoting_Upstream_FiniteLayerCake
-- name    : MetricVoting_Upstream_FiniteLayerCake
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:07:07.207324+00:00
-- url     : https://prove2.me/theorems/f6a735a1-2959-5435-bcf4-295c1cd7477d
-- title:
--   Finite layer-cake identities
-- statement:
--   This file evaluates the interval and tail integrals of a finite weighted sum
--   of strict-tail indicators.  The resulting truncated part and tail excess are
--   the two pieces used in the representative Maximal-lottery estimate.

import Definitions.hex_42.hex_75.Def_MetricVoting_BiasedMetric_CharacterizationProof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite layer-cake identities

This file evaluates the interval and tail integrals of a finite weighted sum
of strict-tail indicators.  The resulting truncated part and tail excess are
the two pieces used in the representative Maximal-lottery estimate.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators Interval
open MetricVoting.BiasedMetric MeasureTheory Set

noncomputable section

universe u v

/-- The integral of one strict-tail indicator over `[0, tau]` is the cutoff
truncated at `tau`. -/
theorem integral_tailIndicator_zero_to
    (a tau : Real) (ha : 0 ≤ a) (htau : 0 ≤ tau) :
    (∫ t in (0 : Real)..tau, if t < a then (1 : Real) else 0) =
      min a tau := by
  rw [intervalIntegral.integral_of_le htau]
  have hfun : (fun t : Real ↦ if t < a then (1 : Real) else 0) =
      (Set.Iio a).indicator (fun _ ↦ (1 : Real)) := by
    funext t
    by_cases hta : t < a <;> simp [hta]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Iio]
  rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
  by_cases h : a ≤ tau
  · have hinter : Set.Iio a ∩ Set.Ioc (0 : Real) tau = Set.Ioo 0 a := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨hta, ht0, _htTau⟩
        exact ⟨ht0, hta⟩
      · rintro ⟨ht0, hta⟩
        exact ⟨hta, ht0, hta.le.trans h⟩
    rw [hinter]
    simp [ha, min_eq_left h]
  · have htaua : tau < a := lt_of_not_ge h
    have hinter : Set.Iio a ∩ Set.Ioc (0 : Real) tau = Set.Ioc 0 tau := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ioc]
      constructor
      · exact fun ht ↦ ht.2
      · rintro ⟨ht0, htTau⟩
        exact ⟨htTau.trans_lt htaua, ht0, htTau⟩
    rw [hinter]
    simp [htau, min_eq_right htaua.le]

/-- A strict-tail indicator is interval integrable on every nonnegative
finite interval. -/
theorem intervalIntegrable_tailIndicator
    (a tau : Real) (ha : 0 ≤ a) (htau : 0 ≤ tau) :
    IntervalIntegrable (fun t : Real ↦ if t < a then (1 : Real) else 0)
      MeasureTheory.volume 0 tau := by
  rw [intervalIntegrable_iff, uIoc_of_le htau]
  exact
    (MetricVoting.BiasedMetric.integrableOn_Ici_tailIndicator ha).mono_set
      (by intro t ht; exact ht.1.le)

/-- Finite weighted layer-cake identity on `[0, tau]`.  No normalization of
the weights is needed. -/
theorem integral_weightedTail_zero_to
    {ι : Type*} (s : Finset ι) (weight cutoff : ι → Real)
    (tau : Real) (hcutoff : ∀ i ∈ s, 0 ≤ cutoff i) (htau : 0 ≤ tau) :
    (∫ t in (0 : Real)..tau,
      ∑ i ∈ s, weight i * (if t < cutoff i then (1 : Real) else 0)) =
      ∑ i ∈ s, weight i * min (cutoff i) tau := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul,
      integral_tailIndicator_zero_to (cutoff i) tau (hcutoff i hi) htau]
  · intro i hi
    exact (intervalIntegrable_tailIndicator (cutoff i) tau
      (hcutoff i hi) htau).const_mul (weight i)

/-- The integral of one strict-tail indicator above `tau` is its positive
excess over `tau`. -/
theorem integral_tailIndicator_from
    (a tau : Real) :
    (∫ t in Set.Ici tau, if t < a then (1 : Real) else 0) =
      max (a - tau) 0 := by
  have hfun : (fun t : Real ↦ if t < a then (1 : Real) else 0) =
      (Set.Iio a).indicator (fun _ ↦ (1 : Real)) := by
    funext t
    by_cases hta : t < a <;> simp [hta]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Iio]
  rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
  by_cases h : tau < a
  · have hinter : Set.Iio a ∩ Set.Ici tau = Set.Ico tau a := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ici, mem_Ico]
      constructor
      · rintro ⟨hta, htau⟩
        exact ⟨htau, hta⟩
      · rintro ⟨htau, hta⟩
        exact ⟨hta, htau⟩
    rw [hinter]
    simp [max_eq_left (sub_nonneg.mpr h.le)]
  · have hinter : Set.Iio a ∩ Set.Ici tau = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ici, mem_empty_iff_false,
        iff_false]
      intro ht
      exact (not_lt_of_ge (le_of_not_gt h)) (ht.2.trans_lt ht.1)
    rw [hinter]
    simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

/-- A nonnegative strict-tail indicator is integrable above a nonnegative
threshold. -/
theorem integrableOn_Ici_tailIndicator_from
    (a tau : Real) (ha : 0 ≤ a) (htau : 0 ≤ tau) :
    IntegrableOn (fun t : Real ↦ if t < a then (1 : Real) else 0)
      (Set.Ici tau) := by
  exact
    (MetricVoting.BiasedMetric.integrableOn_Ici_tailIndicator ha).mono_set
      (by intro t ht; exact htau.trans ht)

/-- Finite weighted layer-cake identity above `tau`. -/
theorem integral_weightedTail_from
    {ι : Type*} (s : Finset ι) (weight cutoff : ι → Real)
    (tau : Real) (hcutoff : ∀ i ∈ s, 0 ≤ cutoff i) (htau : 0 ≤ tau) :
    (∫ t in Set.Ici tau,
      ∑ i ∈ s, weight i * (if t < cutoff i then (1 : Real) else 0)) =
      ∑ i ∈ s, weight i * max (cutoff i - tau) 0 := by
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [MeasureTheory.integral_const_mul,
      integral_tailIndicator_from (cutoff i) tau]
  · intro i hi
    exact (integrableOn_Ici_tailIndicator_from (cutoff i) tau
      (hcutoff i hi) htau).const_mul (weight i)

/-- A cutoff is the sum of its truncation and its positive tail excess. -/
theorem min_add_tailExcess (a tau : Real) :
    min a tau + max (a - tau) 0 = a := by
  by_cases h : a ≤ tau
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · have h' : tau ≤ a := le_of_not_ge h
    rw [min_eq_right h', max_eq_left (sub_nonneg.mpr h')]
    ring

/-- Weighted finite form of the truncation/tail decomposition. -/
theorem weighted_min_add_tailExcess
    {ι : Type*} (s : Finset ι) (weight cutoff : ι → Real) (tau : Real) :
    (∑ i ∈ s, weight i * min (cutoff i) tau) +
        ∑ i ∈ s, weight i * max (cutoff i - tau) 0 =
      ∑ i ∈ s, weight i * cutoff i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [← mul_add, min_add_tailExcess]

/-- If every active cutoff has excess at most `B`, its weighted total excess
is at most `B` times the active mass. -/
theorem weighted_tailExcess_le_mul_activeMass
    {ι : Type*} (s : Finset ι) (weight cutoff : ι → Real)
    (tau B : Real)
    (hweight : ∀ i ∈ s, 0 ≤ weight i)
    (hB : ∀ i ∈ s, tau < cutoff i → cutoff i - tau ≤ B) :
    (∑ i ∈ s, weight i * max (cutoff i - tau) 0) ≤
      B * ∑ i ∈ s.filter (fun i ↦ tau < cutoff i), weight i := by
  classical
  calc
    (∑ i ∈ s, weight i * max (cutoff i - tau) 0) ≤
        ∑ i ∈ s, if tau < cutoff i then B * weight i else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hactive : tau < cutoff i
      · rw [if_pos hactive, max_eq_left (sub_nonneg.mpr hactive.le)]
        have hmul :=
          mul_le_mul_of_nonneg_left (hB i hi hactive) (hweight i hi)
        nlinarith
      · rw [if_neg hactive,
          max_eq_right (sub_nonpos.mpr (le_of_not_gt hactive))]
        simp
    _ = B * ∑ i ∈ s.filter (fun i ↦ tau < cutoff i), weight i := by
      rw [Finset.mul_sum]
      simp [Finset.sum_filter]

/-- The truncated integral of `ell` is the finite average of the truncated
ordinal cutoffs.  This is the layer-cake bridge used by the Maximal-lottery
representative estimate. -/
theorem integral_ell_zero_to_eq
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (tau : Real) (htau : 0 ≤ tau) :
    (∫ t in (0 : Real)..tau, ell sigma p x t) =
      finiteAverage fun voter ↦
        ∑ j : C, Lottery.realMass p j *
          min (ellCutoff sigma x voter j) tau := by
  rw [show ell sigma p x = fun t ↦
      finiteAverage fun voter ↦
        ∑ j : C, Lottery.realMass p j *
          (if t < ellCutoff sigma x voter j then (1 : Real) else 0) by
    funext t
    exact ell_eq_finiteAverage_cutoffs sigma p x t]
  unfold finiteAverage
  rw [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum]
  · apply congrArg (fun z : Real ↦ z / (Fintype.card V : Real))
    apply Finset.sum_congr rfl
    intro voter _hv
    simpa only [Finset.sum_filter, Finset.mem_univ, ↓reduceIte] using
      (integral_weightedTail_zero_to (Finset.univ : Finset C)
        (Lottery.realMass p)
        (fun j ↦ ellCutoff sigma x voter j) tau
        (fun j _ ↦ ellCutoff_nonnegative sigma x voter j) htau)
  · intro voter _hv
    rw [show (fun t : Real ↦ ∑ j : C, Lottery.realMass p j *
          (if t < ellCutoff sigma x voter j then (1 : Real) else 0)) =
        ∑ j : C, fun t : Real ↦ Lottery.realMass p j *
          (if t < ellCutoff sigma x voter j then (1 : Real) else 0) by
      funext t
      simp]
    exact IntervalIntegrable.sum Finset.univ (fun j _hj ↦
      (intervalIntegrable_tailIndicator
        (ellCutoff sigma x voter j) tau
        (ellCutoff_nonnegative sigma x voter j) htau).const_mul
          (Lottery.realMass p j))

/-- The tail integral of `ell` is the finite average of the positive excess
of each ordinal cutoff above the threshold. -/
theorem integral_ell_from_eq
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (tau : Real) (htau : 0 ≤ tau) :
    (∫ t in Set.Ici tau, ell sigma p x t) =
      finiteAverage fun voter ↦
        ∑ j : C, Lottery.realMass p j *
          max (ellCutoff sigma x voter j - tau) 0 := by
  rw [show ell sigma p x = fun t ↦
      finiteAverage fun voter ↦
        ∑ j : C, Lottery.realMass p j *
          (if t < ellCutoff sigma x voter j then (1 : Real) else 0) by
    funext t
    exact ell_eq_finiteAverage_cutoffs sigma p x t]
  unfold finiteAverage
  rw [MeasureTheory.integral_div]
  rw [MeasureTheory.integral_finsetSum]
  · apply congrArg (fun z : Real ↦ z / (Fintype.card V : Real))
    apply Finset.sum_congr rfl
    intro voter _hv
    simpa only [Finset.sum_filter, Finset.mem_univ, ↓reduceIte] using
      (integral_weightedTail_from (Finset.univ : Finset C)
        (Lottery.realMass p)
        (fun j ↦ ellCutoff sigma x voter j) tau
        (fun j _ ↦ ellCutoff_nonnegative sigma x voter j) htau)
  · intro voter _hv
    exact MeasureTheory.integrable_finsetSum Finset.univ (fun j _hj ↦
      (integrableOn_Ici_tailIndicator_from
        (ellCutoff sigma x voter j) tau
        (ellCutoff_nonnegative sigma x voter j) htau).const_mul
          (Lottery.realMass p j))

/-- The denominator tail fraction decreases with the threshold. -/
theorem tailFraction_antitone
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) :
    Antitone (tailFraction sigma x) := by
  intro s t hst
  unfold tailFraction finiteAverage
  apply div_le_div_of_nonneg_right
  · apply Finset.sum_le_sum
    intro voter _hv
    by_cases ht : t < voterGap sigma x voter
    · have hs : s < voterGap sigma x voter := hst.trans_lt ht
      simp [ht, hs]
    · simp only [ht, ↓reduceIte]
      split_ifs <;> norm_num
  · positivity

/-- Markov's tail estimate for the finite voter-gap distribution.  It is
valid at every real threshold; the nonnegative-threshold form used in the
paper is an immediate specialization. -/
theorem mul_tailFraction_le_biasedDenominator
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C) (t : Real) :
    t * tailFraction sigma x t ≤ biasedDenominator sigma x := by
  rw [biasedDenominator_eq_finiteAverage_voterGap]
  unfold tailFraction finiteAverage
  rw [mul_div, Finset.mul_sum]
  apply div_le_div_of_nonneg_right
  · apply Finset.sum_le_sum
    intro voter _hv
    by_cases htail : t < voterGap sigma x voter
    · simpa [htail] using htail.le
    · simp [htail, voterGap_nonnegative sigma x voter]
  · positivity

private theorem finiteAverage_mono_layerCake
    {V : Type u} [Fintype V] [Nonempty V]
    {f g : V → Real} (h : ∀ voter, f voter ≤ g voter) :
    finiteAverage f ≤ finiteAverage g := by
  unfold finiteAverage
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun voter _ ↦ h voter) (by positivity)

/-- If every positive-mass candidate has average cutoff at most `B`, then
the `ell` tail above `tau` is at most `B` times the lottery mass on
coordinates strictly above `tau`. -/
theorem integral_ell_from_le_mul_upperCoordinateMass
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (tau B : Real) (htau : 0 ≤ tau)
    (hcutoff : ∀ j : C, 0 < Lottery.realMass p j →
      candidateCutoffAverage sigma x j ≤ B) :
    (∫ t in Set.Ici tau, ell sigma p x t) ≤
      B * ∑ j ∈ Finset.univ.filter (fun j : C ↦ tau < x j),
        Lottery.realMass p j := by
  rw [integral_ell_from_eq sigma p x tau htau]
  have hswap :
      finiteAverage (fun voter ↦
          ∑ j : C, Lottery.realMass p j *
            max (ellCutoff sigma x voter j - tau) 0) =
        ∑ j : C, Lottery.realMass p j *
          finiteAverage (fun voter ↦
            max (ellCutoff sigma x voter j - tau) 0) := by
    unfold finiteAverage
    calc
      (∑ voter : V, ∑ j : C, Lottery.realMass p j *
          max (ellCutoff sigma x voter j - tau) 0) /
            (Fintype.card V : Real) =
          (∑ j : C, Lottery.realMass p j *
            ∑ voter : V, max (ellCutoff sigma x voter j - tau) 0) /
              (Fintype.card V : Real) := by
        apply congrArg (fun z : Real ↦ z / (Fintype.card V : Real))
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _hj
        rw [Finset.mul_sum]
      _ = ∑ j : C, Lottery.realMass p j *
          ((∑ voter : V, max (ellCutoff sigma x voter j - tau) 0) /
            (Fintype.card V : Real)) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _hj
        ring
  rw [hswap]
  calc
    (∑ j : C, Lottery.realMass p j *
        finiteAverage (fun voter ↦
          max (ellCutoff sigma x voter j - tau) 0)) ≤
        ∑ j : C, if tau < x j then
          B * Lottery.realMass p j else 0 := by
      apply Finset.sum_le_sum
      intro j _hj
      by_cases hj : tau < x j
      · rw [if_pos hj]
        by_cases hmass : 0 < Lottery.realMass p j
        · have havg :
              finiteAverage (fun voter ↦
                max (ellCutoff sigma x voter j - tau) 0) ≤
                candidateCutoffAverage sigma x j := by
            unfold candidateCutoffAverage
            apply finiteAverage_mono_layerCake
            intro voter
            exact max_le
              (by linarith [ellCutoff_nonnegative sigma x voter j])
              (ellCutoff_nonnegative sigma x voter j)
          have hle := havg.trans (hcutoff j hmass)
          have hmul := mul_le_mul_of_nonneg_left hle
            (Lottery.realMass_nonneg p j)
          nlinarith
        · have hmass0 : Lottery.realMass p j = 0 :=
            le_antisymm (le_of_not_gt hmass) (Lottery.realMass_nonneg p j)
          simp [hmass0]
      · rw [if_neg hj]
        have hxj : x j ≤ tau := le_of_not_gt hj
        have hzero : ∀ voter : V,
            max (ellCutoff sigma x voter j - tau) 0 = 0 := by
          intro voter
          rw [max_eq_right]
          linarith [ellCutoff_le_coordinate sigma x voter j]
        simp_rw [hzero]
        simp [finiteAverage]
    _ = B * ∑ j ∈ Finset.univ.filter (fun j : C ↦ tau < x j),
        Lottery.realMass p j := by
      rw [Finset.mul_sum]
      simp [Finset.sum_filter]

/-- An almost-everywhere low-threshold comparison between `ell` and the
denominator tail integrates to the denominator plus the constant error times
the threshold.  The strict endpoint in `hpoint` is sufficient because a
singleton has zero Lebesgue measure. -/
theorem integral_ell_zero_to_le_tail_add
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (tau epsilon : Real) (htau : 0 ≤ tau)
    (hpoint : ∀ t : Real, 0 ≤ t → t < tau →
      ell sigma p x t ≤ tailFraction sigma x t + 2 * epsilon) :
    (∫ t in (0 : Real)..tau, ell sigma p x t) ≤
      biasedDenominator sigma x + 2 * epsilon * tau := by
  have hIocIci : Set.Ioc (0 : Real) tau ⊆ Set.Ici 0 := by
    intro t ht
    exact ht.1.le
  have hellOn : IntegrableOn (ell sigma p x) (Set.Ioc 0 tau) :=
    (integrableOn_ell_Ici sigma p x).mono_set hIocIci
  have htailOn : IntegrableOn (tailFraction sigma x) (Set.Ioc 0 tau) :=
    (integrableOn_tailFraction_Ici sigma x).mono_set hIocIci
  have hconstOn : IntegrableOn (fun _ : Real ↦ 2 * epsilon)
      (Set.Ioc 0 tau) := integrableOn_const measure_Ioc_lt_top.ne
  have haddOn : IntegrableOn
      (fun t : Real ↦ tailFraction sigma x t + 2 * epsilon)
      (Set.Ioc 0 tau) := htailOn.add hconstOn
  have hmono : ell sigma p x ≤ᵐ[volume.restrict (Set.Ioc 0 tau)]
      fun t ↦ tailFraction sigma x t + 2 * epsilon := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    have hne : ∀ᵐ t : Real ∂volume, t ≠ tau := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t hne
    intro ht
    exact hpoint t ht.1.le (lt_of_le_of_ne ht.2 hne)
  have hcompare :
      (∫ t in Set.Ioc (0 : Real) tau, ell sigma p x t) ≤
        ∫ t in Set.Ioc (0 : Real) tau,
          (tailFraction sigma x t + 2 * epsilon) :=
    MeasureTheory.integral_mono_ae hellOn haddOn hmono
  have htail :
      (∫ t in Set.Ioc (0 : Real) tau, tailFraction sigma x t) ≤
        biasedDenominator sigma x := by
    unfold biasedDenominator
    exact MeasureTheory.integral_mono_measure
      (Measure.restrict_mono hIocIci le_rfl)
      (Filter.Eventually.of_forall fun t ↦ tailFraction_nonnegative sigma x t)
      (integrableOn_tailFraction_Ici sigma x)
  rw [intervalIntegral.integral_of_le htau]
  calc
    (∫ t in Set.Ioc (0 : Real) tau, ell sigma p x t) ≤
        ∫ t in Set.Ioc (0 : Real) tau,
          (tailFraction sigma x t + 2 * epsilon) := hcompare
    _ = (∫ t in Set.Ioc (0 : Real) tau, tailFraction sigma x t) +
        ∫ _t in Set.Ioc (0 : Real) tau, (2 * epsilon : Real) := by
      rw [MeasureTheory.integral_add htailOn hconstOn]
    _ = (∫ t in Set.Ioc (0 : Real) tau, tailFraction sigma x t) +
        2 * epsilon * tau := by
      congr 1
      rw [MeasureTheory.integral_const]
      simp [htau]
      ring
    _ ≤ biasedDenominator sigma x + 2 * epsilon * tau :=
      add_le_add htail le_rfl

/-- A stronger comparison on the initial interval of length `rho` subtracts
the corresponding rectangular area `beta * rho` from the low-threshold
integral bound. -/
theorem integral_ell_zero_to_le_tail_add_sub_rectangle
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (tau rho epsilon beta : Real)
    (htau : 0 ≤ tau) (hrho : 0 ≤ rho) (hrhole : rho ≤ tau)
    (hnormal : ∀ t : Real, 0 ≤ t → t < tau →
      ell sigma p x t ≤ tailFraction sigma x t + 2 * epsilon)
    (himproved : ∀ t : Real, 0 ≤ t → t < rho →
      ell sigma p x t ≤ tailFraction sigma x t + 2 * epsilon - beta) :
    (∫ t in (0 : Real)..tau, ell sigma p x t) ≤
      biasedDenominator sigma x + 2 * epsilon * tau - beta * rho := by
  let indicator : Real → Real := fun t ↦ if t < rho then 1 else 0
  have hIocIci : Set.Ioc (0 : Real) tau ⊆ Set.Ici 0 := by
    intro t ht
    exact ht.1.le
  have hellOn : IntegrableOn (ell sigma p x) (Set.Ioc 0 tau) :=
    (integrableOn_ell_Ici sigma p x).mono_set hIocIci
  have htailOn : IntegrableOn (tailFraction sigma x) (Set.Ioc 0 tau) :=
    (integrableOn_tailFraction_Ici sigma x).mono_set hIocIci
  have hconstOn : IntegrableOn (fun _ : Real ↦ 2 * epsilon)
      (Set.Ioc 0 tau) := integrableOn_const measure_Ioc_lt_top.ne
  have hindicatorOn : IntegrableOn indicator (Set.Ioc 0 tau) := by
    exact (integrableOn_Ici_tailIndicator_from rho 0 hrho le_rfl).mono_set hIocIci
  have hcomparisonOn : IntegrableOn
      (fun t : Real ↦ tailFraction sigma x t + 2 * epsilon -
        beta * indicator t) (Set.Ioc 0 tau) :=
    (htailOn.add hconstOn).sub (hindicatorOn.const_mul beta)
  have hmono : ell sigma p x ≤ᵐ[volume.restrict (Set.Ioc 0 tau)]
      fun t ↦ tailFraction sigma x t + 2 * epsilon - beta * indicator t := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    have hne : ∀ᵐ t : Real ∂volume, t ≠ tau := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t hne
    intro ht
    have httau : t < tau := lt_of_le_of_ne ht.2 hne
    by_cases htrho : t < rho
    · simpa [indicator, htrho] using himproved t ht.1.le htrho
    · simpa [indicator, htrho] using hnormal t ht.1.le httau
  have hcompare :
      (∫ t in Set.Ioc (0 : Real) tau, ell sigma p x t) ≤
        ∫ t in Set.Ioc (0 : Real) tau,
          (tailFraction sigma x t + 2 * epsilon - beta * indicator t) :=
    MeasureTheory.integral_mono_ae hellOn hcomparisonOn hmono
  have htail :
      (∫ t in Set.Ioc (0 : Real) tau, tailFraction sigma x t) ≤
        biasedDenominator sigma x := by
    unfold biasedDenominator
    exact MeasureTheory.integral_mono_measure
      (Measure.restrict_mono hIocIci le_rfl)
      (Filter.Eventually.of_forall fun t ↦ tailFraction_nonnegative sigma x t)
      (integrableOn_tailFraction_Ici sigma x)
  have hconst :
      (∫ _t in Set.Ioc (0 : Real) tau, (2 * epsilon : Real)) =
        2 * epsilon * tau := by
    rw [MeasureTheory.integral_const]
    simp [htau]
    ring
  have hindicator :
      (∫ t in Set.Ioc (0 : Real) tau, indicator t) = rho := by
    rw [← intervalIntegral.integral_of_le htau]
    simpa [indicator, min_eq_left hrhole] using
      (integral_tailIndicator_zero_to rho tau hrho htau)
  have hbetaIndicator :
      (∫ t in Set.Ioc (0 : Real) tau, beta * indicator t) =
        beta * ∫ t in Set.Ioc (0 : Real) tau, indicator t := by
    exact MeasureTheory.integral_const_mul beta indicator
  rw [intervalIntegral.integral_of_le htau]
  calc
    (∫ t in Set.Ioc (0 : Real) tau, ell sigma p x t) ≤
        ∫ t in Set.Ioc (0 : Real) tau,
          (tailFraction sigma x t + 2 * epsilon - beta * indicator t) := hcompare
    _ = ((∫ t in Set.Ioc (0 : Real) tau, tailFraction sigma x t) +
          ∫ _t in Set.Ioc (0 : Real) tau, (2 * epsilon : Real)) -
        beta * ∫ t in Set.Ioc (0 : Real) tau, indicator t := by
      calc
        (∫ t in Set.Ioc (0 : Real) tau,
            (tailFraction sigma x t + 2 * epsilon - beta * indicator t)) =
            (∫ t in Set.Ioc (0 : Real) tau,
              (tailFraction sigma x t + 2 * epsilon)) -
              ∫ t in Set.Ioc (0 : Real) tau, beta * indicator t := by
          exact MeasureTheory.integral_sub (htailOn.add hconstOn)
            (hindicatorOn.const_mul beta)
        _ = ((∫ t in Set.Ioc (0 : Real) tau, tailFraction sigma x t) +
              ∫ _t in Set.Ioc (0 : Real) tau, (2 * epsilon : Real)) -
            beta * ∫ t in Set.Ioc (0 : Real) tau, indicator t := by
          rw [MeasureTheory.integral_add htailOn hconstOn]
          rw [hbetaIndicator]
    _ = (∫ t in Set.Ioc (0 : Real) tau, tailFraction sigma x t) +
          2 * epsilon * tau - beta * rho := by
      rw [hconst, hindicator]
    _ ≤ biasedDenominator sigma x + 2 * epsilon * tau - beta * rho := by
      linarith

private theorem cutoff_le_truncation_add_earlierTail
    (a tau rho : Real) (htr : tau ≤ rho) :
    a ≤ min a rho + max (a - tau) 0 := by
  by_cases h : a ≤ rho
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (le_max_right _ _)
  · have hrhoa : rho ≤ a := le_of_not_ge h
    have htaua : tau ≤ a := htr.trans hrhoa
    rw [min_eq_right hrhoa, max_eq_left (sub_nonneg.mpr htaua)]
    linarith

/-- If `tau ≤ rho`, then the full numerator is bounded by its truncation at
`rho` plus its (larger) tail beginning at `tau`. -/
theorem biasedNumerator_le_integral_zero_to_add_earlierTail
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (tau rho : Real) (htau : 0 ≤ tau) (hrho : 0 ≤ rho)
    (htr : tau ≤ rho) :
    biasedNumerator sigma p x ≤
      (∫ t in (0 : Real)..rho, ell sigma p x t) +
        ∫ t in Set.Ici tau, ell sigma p x t := by
  rw [biasedNumerator_eq_finiteThresholdSum,
    integral_ell_zero_to_eq sigma p x rho hrho,
    integral_ell_from_eq sigma p x tau htau]
  unfold finiteBiasedNumerator finiteAverage
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right
  · apply Finset.sum_le_sum
    intro voter _hv
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _hj
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (cutoff_le_truncation_add_earlierTail
        (ellCutoff sigma x voter j) tau rho htr)
      (Lottery.realMass_nonneg p j)
  · positivity

end

end MetricVoting.Upstream


