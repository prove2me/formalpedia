-- Prove2me | Definitions.hex_69.hex_84.Def_MetricVoting_BiasedMetric_Reduction
-- name    : MetricVoting_BiasedMetric_Reduction
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:50:44.916958+00:00
-- url     : https://prove2.me/theorems/6984a786-52e2-5783-b427-6e4d83dff335
-- title:
--   Support-normalized reduction
-- statement:
--   This file proves the clipping-and-rescaling reduction in
--   `lem:support-normalized-reduction`.  The proof uses the finite threshold-sum
--   forms of the numerator and denominator, so the public quantities remain the
--   Lebesgue integrals from `BiasedMetric.Definitions`.

import Definitions.hex_3a.hex_fc.Def_MetricVoting_BiasedMetric_Definitions

/-!
# Support-normalized reduction

This file proves the clipping-and-rescaling reduction in
`lem:support-normalized-reduction`.  The proof uses the finite threshold-sum
forms of the numerator and denominator, so the public quantities remain the
Lebesgue integrals from `BiasedMetric.Definitions`.
-/

set_option autoImplicit false

namespace MetricVoting.BiasedMetric

open scoped BigOperators ENNReal

universe u v

/-- The largest coordinate attained by an entry of a nonempty ordered list. -/
noncomputable def listMaximum {K : ℕ} {C : Type v} (L : KList K C)
    (hK : 0 < K) (x : NormalizedVector C) : ℝ := by
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x (L i))

theorem listMaximum_nonnegative {K : ℕ} {C : Type v} (L : KList K C)
    (hK : 0 < K) (x : NormalizedVector C) :
    0 ≤ listMaximum L hK x := by
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact (x.nonnegative (L (Classical.choice inferInstance))).trans
    (Finset.le_sup' (fun i : Fin K ↦ x (L i)) (Finset.mem_univ _))

theorem listMaximum_le_one {K : ℕ} {C : Type v} (L : KList K C)
    (hK : 0 < K) (x : NormalizedVector C) :
    listMaximum L hK x ≤ 1 := by
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  unfold listMaximum
  rw [Finset.sup'_le_iff]
  intro i _hi
  exact x.le_one (L i)

theorem listEntry_le_listMaximum {K : ℕ} {C : Type v} (L : KList K C)
    (hK : 0 < K) (x : NormalizedVector C) (i : Fin K) :
    x (L i) ≤ listMaximum L hK x := by
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact Finset.le_sup' (fun j : Fin K ↦ x (L j)) (Finset.mem_univ i)

theorem exists_listEntry_eq_listMaximum {K : ℕ} {C : Type v}
    (L : KList K C) (hK : 0 < K) (x : NormalizedVector C) :
    ∃ i : Fin K, x (L i) = listMaximum L hK x := by
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  unfold listMaximum
  obtain ⟨i, _hi, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin K ↦ x (L j))
  exact ⟨i, hmax.symm⟩

/-- Coordinatewise clipping at a positive height, followed by rescaling. -/
noncomputable def clipRescale {C : Type v} (x : NormalizedVector C)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) : NormalizedVector C where
  toFun c := min (x c) h / h
  nonnegative c := div_nonneg (le_min (x.nonnegative c) hh.le) hh.le
  le_one c := (div_le_one hh).2 (min_le_right _ _)
  exists_zero := by
    obtain ⟨c, hc⟩ := x.exists_zero
    exact ⟨c, by simp [hc, hh.le]⟩
  exists_one := by
    obtain ⟨c, hc⟩ := x.exists_one
    exact ⟨c, by simp [hc, min_eq_right hh1, hh.ne']⟩

@[simp]
theorem clipRescale_apply {C : Type v} (x : NormalizedVector C)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (c : C) :
    clipRescale x h hh hh1 c = min (x c) h / h :=
  rfl

theorem clipRescale_apply_of_le {C : Type v} (x : NormalizedVector C)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (c : C) (hc : x c ≤ h) :
    clipRescale x h hh hh1 c = x c / h := by
  simp [clipRescale_apply, min_eq_left hc]

/-- Complementing a normalized vector preserves normalization. -/
noncomputable def complementVector {C : Type v}
    (x : NormalizedVector C) : NormalizedVector C where
  toFun c := 1 - x c
  nonnegative c := sub_nonneg.mpr (x.le_one c)
  le_one c := by linarith [x.nonnegative c]
  exists_zero := by
    obtain ⟨c, hc⟩ := x.exists_one
    exact ⟨c, by simp [hc]⟩
  exists_one := by
    obtain ⟨c, hc⟩ := x.exists_zero
    exact ⟨c, by simp [hc]⟩

@[simp]
theorem complementVector_apply {C : Type v} (x : NormalizedVector C) (c : C) :
    complementVector x c = 1 - x c :=
  rfl

/-- Every candidate with positive mass under a uniform list lottery occurs in
the list. -/
theorem exists_listEntry_of_pos_mass {K : ℕ} {C : Type v} [Fintype C]
    (L : KList K C) (hK : 0 < K) (c : C)
    (hc : 0 < Lottery.realMass (KList.toLottery L hK) c) :
    ∃ i : Fin K, L i = c := by
  have hcne : KList.toLottery L hK c ≠ 0 := by
    intro hzero
    simp [Lottery.realMass, hzero] at hc
  have hcPmf : 0 < KList.toLottery L hK c := by
    exact bot_lt_iff_ne_bot.mpr hcne
  have hsupport : c ∈ (KList.toLottery L hK).support := by
    exact (PMF.apply_pos_iff (KList.toLottery L hK) c).mp hcPmf
  simpa [KList.toLottery] using hsupport

/-- A candidate absent from a list has zero real mass under its uniform list
lottery. -/
theorem realMass_toLottery_eq_zero_of_forall_ne {K : ℕ} {C : Type v}
    [Fintype C] (L : KList K C) (hK : 0 < K) (c : C)
    (hc : ∀ i : Fin K, L i ≠ c) :
    Lottery.realMass (KList.toLottery L hK) c = 0 := by
  by_contra hne
  have hpos : 0 < Lottery.realMass (KList.toLottery L hK) c :=
    lt_of_le_of_ne (Lottery.realMass_nonneg _ _) (Ne.symm hne)
  obtain ⟨i, hi⟩ := exists_listEntry_of_pos_mass L hK c hpos
  exact hc i hi

/-- Clipping and rescaling divides the numerator cutoff for every candidate
that occurs in the list by the clipping height. -/
theorem ellCutoff_clipRescale_of_listEntry {V : Type u} {C : Type v}
    {K : ℕ} [Fintype C] (sigma : Profile V C) (L : KList K C)
    (hK : 0 < K) (x : NormalizedVector C) (h : ℝ) (hh : 0 < h)
    (hh1 : h ≤ 1) (hmax : h = listMaximum L hK x)
    (voter : V) (i : Fin K) :
    ellCutoff sigma (clipRescale x h hh hh1) voter (L i) =
      ellCutoff sigma x voter (L i) / h := by
  have hentry : x (L i) ≤ h := by
    rw [hmax]
    exact listEntry_le_listMaximum L hK x i
  have hcut : ellCutoff sigma x voter (L i) ≤ h :=
    (Finset.inf'_le x (self_mem_badCandidates sigma voter (L i))).trans hentry
  apply le_antisymm
  · obtain ⟨a, ha, hxa⟩ := exists_badCandidate_eq_ellCutoff sigma x voter (L i)
    calc
      ellCutoff sigma (clipRescale x h hh hh1) voter (L i) ≤
          clipRescale x h hh hh1 a :=
        Finset.inf'_le _ ha
      _ = ellCutoff sigma x voter (L i) / h := by
        rw [clipRescale_apply, ← hxa, min_eq_left hcut]
  · unfold ellCutoff
    apply Finset.le_inf'
    intro a ha
    rw [clipRescale_apply]
    exact div_le_div_of_nonneg_right
      (le_min (Finset.inf'_le x ha) hcut) hh.le

/-- The list numerator scales exactly under clipping and rescaling. -/
theorem biasedNumerator_clipRescale {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (L : KList K C) (hK : 0 < K)
    (x : NormalizedVector C) (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hmax : h = listMaximum L hK x) :
    biasedNumerator sigma (KList.toLottery L hK) (clipRescale x h hh hh1) =
      biasedNumerator sigma (KList.toLottery L hK) x / h := by
  rw [biasedNumerator_eq_finiteThresholdSum,
    biasedNumerator_eq_finiteThresholdSum]
  unfold finiteBiasedNumerator finiteAverage
  have hsum :
      (∑ voter : V, ∑ j : C, Lottery.realMass (KList.toLottery L hK) j *
          ellCutoff sigma (clipRescale x h hh hh1) voter j) =
        (∑ voter : V, ∑ j : C, Lottery.realMass (KList.toLottery L hK) j *
          ellCutoff sigma x voter j) / h := by
    calc
      (∑ voter : V, ∑ j : C, Lottery.realMass (KList.toLottery L hK) j *
          ellCutoff sigma (clipRescale x h hh hh1) voter j) =
          ∑ voter : V, (∑ j : C,
            Lottery.realMass (KList.toLottery L hK) j *
              ellCutoff sigma x voter j) / h := by
        apply Finset.sum_congr rfl
        intro voter _hv
        calc
          (∑ j : C, Lottery.realMass (KList.toLottery L hK) j *
              ellCutoff sigma (clipRescale x h hh hh1) voter j) =
              ∑ j : C, (Lottery.realMass (KList.toLottery L hK) j *
                ellCutoff sigma x voter j) / h := by
            apply Finset.sum_congr rfl
            intro j _hj
            by_cases hj : ∃ i : Fin K, L i = j
            · obtain ⟨i, rfl⟩ := hj
              rw [ellCutoff_clipRescale_of_listEntry sigma L hK x h hh hh1 hmax voter i]
              ring
            · have hmass : Lottery.realMass (KList.toLottery L hK) j = 0 :=
                realMass_toLottery_eq_zero_of_forall_ne L hK j (by simpa using hj)
              simp [hmass]
          _ = (∑ j : C, Lottery.realMass (KList.toLottery L hK) j *
                ellCutoff sigma x voter j) / h := by
            rw [Finset.sum_div]
      _ = (∑ voter : V, ∑ j : C,
            Lottery.realMass (KList.toLottery L hK) j *
              ellCutoff sigma x voter j) / h := by
        rw [Finset.sum_div]
  rw [hsum]
  ring

/-- Upper clipping cannot increase a positive pair gap after accounting for
the common rescaling factor. -/
theorem positivePart_clip_le (a b h : ℝ) (hh : 0 < h) :
    max (min a h / h - min b h / h) 0 ≤ max (a - b) 0 / h := by
  have hdirected : min a h - min b h ≤ max (a - b) 0 := by
    by_cases hab : a ≤ b
    · have hmin : min a h ≤ min b h := min_le_min_right h hab
      rw [max_eq_right (sub_nonpos.mpr hab)]
      linarith
    · have hba : b < a := lt_of_not_ge hab
      rw [max_eq_left (sub_nonneg.mpr hba.le)]
      by_cases ha : a ≤ h
      · have hb : b ≤ h := hba.le.trans ha
        simp [min_eq_left ha, min_eq_left hb]
      · have hha : h ≤ a := le_of_not_ge ha
        by_cases hb : b ≤ h
        · simp [min_eq_right hha, min_eq_left hb]
          linarith
        · have hhb : h ≤ b := le_of_not_ge hb
          simp [min_eq_right hha, min_eq_right hhb]
          linarith
  have hscaled : min a h / h - min b h / h ≤ max (a - b) 0 / h := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hdirected hh.le
  exact max_le hscaled (div_nonneg (le_max_right _ _) hh.le)

theorem pairGap_clipRescale_le {V : Type u} {C : Type v}
    (sigma : Profile V C) (x : NormalizedVector C) (h : ℝ)
    (hh : 0 < h) (hh1 : h ≤ 1) (voter : V) (a b : C) :
    pairGap sigma (clipRescale x h hh hh1) voter (a, b) ≤
      pairGap sigma x voter (a, b) / h := by
  simp only [pairGap]
  by_cases hab : Profile.RanksAbove sigma voter a b
  · simp only [if_pos hab, clipRescale_apply]
    exact positivePart_clip_le (x a) (x b) h hh
  · simp [hab]

theorem voterGap_clipRescale_le {V : Type u} {C : Type v}
    [Fintype C] [Nonempty C] (sigma : Profile V C)
    (x : NormalizedVector C) (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (voter : V) :
    voterGap sigma (clipRescale x h hh hh1) voter ≤
      voterGap sigma x voter / h := by
  unfold voterGap
  rw [Finset.sup'_le_iff]
  intro pair _hpair
  calc
    pairGap sigma (clipRescale x h hh hh1) voter pair ≤
        pairGap sigma x voter pair / h :=
      pairGap_clipRescale_le sigma x h hh hh1 voter pair.1 pair.2
    _ ≤ (Finset.univ.product Finset.univ).sup'
          (Finset.univ_nonempty.product Finset.univ_nonempty)
          (pairGap sigma x voter) / h :=
      div_le_div_of_nonneg_right (Finset.le_sup' _ _hpair)
        hh.le

/-- The list denominator can only decrease, after accounting for the common
rescaling factor. -/
theorem biasedDenominator_clipRescale_le {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C)
    (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    biasedDenominator sigma (clipRescale x h hh hh1) ≤
      biasedDenominator sigma x / h := by
  rw [biasedDenominator_eq_finiteAverage_voterGap,
    biasedDenominator_eq_finiteAverage_voterGap]
  unfold finiteAverage
  have hsum :
      (∑ voter : V, voterGap sigma (clipRescale x h hh hh1) voter) ≤
        ∑ voter : V, voterGap sigma x voter / h :=
    Finset.sum_le_sum fun voter _hv ↦
      voterGap_clipRescale_le sigma x h hh hh1 voter
  rw [← Finset.sum_div] at hsum
  calc
    (∑ v : V, voterGap sigma (clipRescale x h hh hh1) v) /
          (Fintype.card V : ℝ) ≤
        ((∑ v : V, voterGap sigma x v) / h) /
          (Fintype.card V : ℝ) :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = (∑ v : V, voterGap sigma x v) / (Fintype.card V : ℝ) / h := by ring

/-- The fixed-vector extended ratio cannot decrease under the clipping and
rescaling used by the support-normalized reduction. -/
theorem fixedVectorLambda_le_clipRescale {V : Type u} {C : Type v}
    {K : ℕ} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 0 < K)
    (x : NormalizedVector C) (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hmax : h = listMaximum L hK x) :
    fixedVectorLambda sigma (KList.toLottery L hK) x ≤
      fixedVectorLambda sigma (KList.toLottery L hK)
        (clipRescale x h hh hh1) := by
  let y := clipRescale x h hh hh1
  let p := KList.toLottery L hK
  have hLscale : biasedNumerator sigma p y = biasedNumerator sigma p x / h :=
    biasedNumerator_clipRescale sigma L hK x h hh hh1 hmax
  have hRscale : biasedDenominator sigma y ≤ biasedDenominator sigma x / h :=
    biasedDenominator_clipRescale_le sigma x h hh hh1
  have hLx : 0 ≤ biasedNumerator sigma p x := biasedNumerator_nonnegative sigma p x
  have hLy : 0 ≤ biasedNumerator sigma p y := biasedNumerator_nonnegative sigma p y
  have hRx : 0 ≤ biasedDenominator sigma x := biasedDenominator_nonnegative sigma x
  have hRy : 0 ≤ biasedDenominator sigma y := biasedDenominator_nonnegative sigma y
  change fixedVectorLambda sigma p x ≤ fixedVectorLambda sigma p y
  by_cases hRy0 : biasedDenominator sigma y = 0
  · by_cases hLy0 : biasedNumerator sigma p y = 0
    · have hLx0 : biasedNumerator sigma p x = 0 := by
        rw [hLy0] at hLscale
        have := hLscale.symm
        exact (div_eq_zero_iff).mp this |>.resolve_right hh.ne'
      simp [fixedVectorLambda, extendedRatio, hLx0, hLy0]
    · have hLypos : 0 < biasedNumerator sigma p y :=
        lt_of_le_of_ne hLy (Ne.symm hLy0)
      rw [fixedVectorLambda_eq_top sigma p y hLypos hRy0]
      exact le_top
  · have hRypos : 0 < biasedDenominator sigma y :=
      lt_of_le_of_ne hRy (Ne.symm hRy0)
    have hRxpos : 0 < biasedDenominator sigma x := by
      have : 0 < biasedDenominator sigma x / h := hRypos.trans_le hRscale
      by_contra hnot
      have hzero : biasedDenominator sigma x = 0 :=
        le_antisymm (le_of_not_gt hnot) hRx
      simp [hzero] at this
    rw [fixedVectorLambda_of_pos_denominator sigma p x hRxpos,
      fixedVectorLambda_of_pos_denominator sigma p y hRypos]
    apply ENNReal.ofReal_le_ofReal
    have hLidentity : biasedNumerator sigma p x = h * biasedNumerator sigma p y := by
      rw [hLscale]
      field_simp [hh.ne']
    have hRidentity : h * biasedDenominator sigma y ≤ biasedDenominator sigma x := by
      simpa [mul_comm] using (le_div_iff₀ hh).mp hRscale
    rw [hLidentity]
    exact (div_le_div_iff₀ hRxpos hRypos).2 (by
      have hmul := mul_le_mul_of_nonneg_left hRidentity hLy
      nlinarith)

/-- If every list entry has coordinate zero, then the list numerator is zero. -/
theorem biasedNumerator_eq_zero_of_listMaximum_eq_zero
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (L : KList K C) (hK : 0 < K)
    (x : NormalizedVector C) (hmax : listMaximum L hK x = 0) :
    biasedNumerator sigma (KList.toLottery L hK) x = 0 := by
  rw [biasedNumerator_eq_finiteThresholdSum]
  unfold finiteBiasedNumerator finiteAverage
  apply div_eq_zero_iff.mpr
  left
  apply Finset.sum_eq_zero
  intro voter _hv
  apply Finset.sum_eq_zero
  intro c _hc
  by_cases hc : ∃ i : Fin K, L i = c
  · obtain ⟨i, rfl⟩ := hc
    have hentry : x (L i) = 0 := by
      apply le_antisymm
      · simpa [hmax] using listEntry_le_listMaximum L hK x i
      · exact x.nonnegative (L i)
    have hcut : ellCutoff sigma x voter (L i) = 0 := by
      apply le_antisymm
      · exact (Finset.inf'_le x (self_mem_badCandidates sigma voter (L i))).trans_eq hentry
      · exact ellCutoff_nonnegative sigma x voter (L i)
    simp [hcut]
  · have hmass : Lottery.realMass (KList.toLottery L hK) c = 0 :=
      realMass_toLottery_eq_zero_of_forall_ne L hK c (by simpa using hc)
    simp [hmass]

/-- Every fixed normalized vector is dominated by a support-normalized one. -/
theorem exists_supportNormalized_ge_fixedVectorLambda
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 0 < K)
    (x : NormalizedVector C) :
    ∃ y : NormalizedVector C,
      y ∈ ListSupportNormalized L hK ∧
        fixedVectorLambda sigma (KList.toLottery L hK) x ≤
          fixedVectorLambda sigma (KList.toLottery L hK) y := by
  let h := listMaximum L hK x
  have hh0 : 0 ≤ h := listMaximum_nonnegative L hK x
  have hh1 : h ≤ 1 := listMaximum_le_one L hK x
  by_cases hh : h = 0
  · let y := complementVector x
    have hentry0 : x (L ⟨0, hK⟩) = 0 := by
      apply le_antisymm
      · have := listEntry_le_listMaximum L hK x ⟨0, hK⟩
        simpa [h, hh] using this
      · exact x.nonnegative _
    have hySupport : y ∈ ListSupportNormalized L hK := by
      rw [mem_ListSupportNormalized_iff]
      exact ⟨⟨0, hK⟩, by simp [y, hentry0]⟩
    have hLzero : biasedNumerator sigma (KList.toLottery L hK) x = 0 :=
      biasedNumerator_eq_zero_of_listMaximum_eq_zero sigma L hK x (by simpa [h] using hh)
    refine ⟨y, hySupport, ?_⟩
    simp [fixedVectorLambda, extendedRatio, hLzero]
  · have hhpos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh)
    let y := clipRescale x h hhpos hh1
    obtain ⟨i, hi⟩ := exists_listEntry_eq_listMaximum L hK x
    have hySupport : y ∈ ListSupportNormalized L hK := by
      rw [mem_ListSupportNormalized_iff]
      refine ⟨i, ?_⟩
      rw [clipRescale_apply_of_le x h hhpos hh1 (L i)]
      · rw [hi]
        exact div_self hh
      · rw [hi]
    exact ⟨y, hySupport,
      fixedVectorLambda_le_clipRescale sigma L hK x h hhpos hh1 rfl⟩

/-- `lem:support-normalized-reduction`: for a nonempty ordered list, the
fixed-vector supremum is unchanged when it is restricted to vectors whose
maximum is attained on the list support. -/
theorem supportNormalizedReduction
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 0 < K) :
    listLambda sigma L hK = listSupportNormalizedLambda sigma L hK := by
  apply le_antisymm
  · unfold listLambda lambda listSupportNormalizedLambda supportNormalizedLambda
    apply iSup_le
    intro x
    obtain ⟨y, hy, hxy⟩ :=
      exists_supportNormalized_ge_fixedVectorLambda sigma L hK x
    exact hxy.trans (le_iSup (fun z : ListSupportNormalized L hK ↦
      fixedVectorLambda sigma (KList.toLottery L hK) z.1) ⟨y, hy⟩)
  · unfold listLambda lambda listSupportNormalizedLambda supportNormalizedLambda
    apply iSup_le
    intro x
    exact le_iSup (fun y : NormalizedVector C ↦
      fixedVectorLambda sigma (KList.toLottery L hK) y) x.1

end MetricVoting.BiasedMetric


