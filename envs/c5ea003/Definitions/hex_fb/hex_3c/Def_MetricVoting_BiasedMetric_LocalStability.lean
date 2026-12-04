-- Prove2me | Definitions.hex_fb.hex_3c.Def_MetricVoting_BiasedMetric_LocalStability
-- name    : MetricVoting_BiasedMetric_LocalStability
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:59:39.108038+00:00
-- url     : https://prove2.me/theorems/fb3c2377-88e7-58a8-9e1f-292a612865ec
-- title:
--   Local stability of bounded biased-metric ratios
-- statement:
--   This file formalizes `lem:denominator-lower-bound`,
--   `eq:local-profile-average-drift`, and
--   `prop:local-profile-ratio-change`.  Deletion retains the subtype of voters
--   different from the deleted voter.

import Definitions.hex_0a.hex_d1.Def_MetricVoting_BiasedMetric_Algebra
import Definitions.hex_69.hex_84.Def_MetricVoting_BiasedMetric_Reduction

/-!
# Local stability of bounded biased-metric ratios

This file formalizes `lem:denominator-lower-bound`,
`eq:local-profile-average-drift`, and
`prop:local-profile-ratio-change`.  Deletion retains the subtype of voters
different from the deleted voter.
-/

set_option autoImplicit false

namespace MetricVoting.BiasedMetric

open scoped BigOperators ENNReal

universe u u' v

/-- A single voter's contribution to the finite threshold-sum numerator. -/
noncomputable def voterNumeratorContribution {V : Type u} {C : Type v}
    [Fintype C] (sigma : Profile V C) (p : Lottery C)
    (x : NormalizedVector C) (voter : V) : ℝ :=
  ∑ j : C, Lottery.realMass p j * ellCutoff sigma x voter j

theorem voterNumeratorContribution_nonnegative
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (voter : V) :
    0 ≤ voterNumeratorContribution sigma p x voter := by
  unfold voterNumeratorContribution
  exact Finset.sum_nonneg fun j _hj ↦
    mul_nonneg (Lottery.realMass_nonneg p j)
      (ellCutoff_nonnegative sigma x voter j)

theorem voterNumeratorContribution_le_one
    {V : Type u} {C : Type v} [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (voter : V) :
    voterNumeratorContribution sigma p x voter ≤ 1 := by
  unfold voterNumeratorContribution
  calc
    (∑ j : C, Lottery.realMass p j * ellCutoff sigma x voter j) ≤
        ∑ j : C, Lottery.realMass p j * 1 := by
      apply Finset.sum_le_sum
      intro j _hj
      exact mul_le_mul_of_nonneg_left (ellCutoff_le_one sigma x voter j)
        (Lottery.realMass_nonneg p j)
    _ = 1 := by simpa using Lottery.sum_realMass_eq_one p

theorem biasedNumerator_eq_finiteAverage_voterContribution
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C) :
    biasedNumerator sigma p x =
      finiteAverage (voterNumeratorContribution sigma p x) := by
  rw [biasedNumerator_eq_finiteThresholdSum]
  rfl

theorem ellCutoff_congr_profile_at
    {V : Type u} {C : Type v} [Fintype C]
    {sigma tau : Profile V C} {voter : V} (h : sigma voter = tau voter)
    (x : NormalizedVector C) (j : C) :
    ellCutoff sigma x voter j = ellCutoff tau x voter j := by
  classical
  have hmem : ∀ a : C,
      a ∈ badCandidates sigma voter j ↔ a ∈ badCandidates tau voter j := by
    intro a
    simp only [mem_badCandidates_iff]
    unfold Profile.RanksAbove Preference.ranksAbove
    rw [h]
  unfold ellCutoff
  apply le_antisymm
  · apply Finset.le_inf'
    intro a ha
    exact Finset.inf'_le x ((hmem a).mpr ha)
  · apply Finset.le_inf'
    intro a ha
    exact Finset.inf'_le x ((hmem a).mp ha)

theorem voterGap_congr_profile_at
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} {voter : V} (h : sigma voter = tau voter)
    (x : NormalizedVector C) :
    voterGap sigma x voter = voterGap tau x voter := by
  classical
  have hpair : pairGap sigma x voter = pairGap tau x voter := by
    funext pair
    simp only [pairGap]
    have hrank : Profile.RanksAbove sigma voter pair.1 pair.2 ↔
        Profile.RanksAbove tau voter pair.1 pair.2 := by
      unfold Profile.RanksAbove Preference.ranksAbove
      rw [h]
    rw [if_congr hrank rfl rfl]
  unfold voterGap
  rw [hpair]

theorem voterNumeratorContribution_congr_profile_at
    {V : Type u} {C : Type v} [Fintype C]
    {sigma tau : Profile V C} {voter : V} (h : sigma voter = tau voter)
    (p : Lottery C) (x : NormalizedVector C) :
    voterNumeratorContribution sigma p x voter =
      voterNumeratorContribution tau p x voter := by
  unfold voterNumeratorContribution
  apply Finset.sum_congr rfl
  intro j _hj
  rw [ellCutoff_congr_profile_at h x j]

/-- Deleting one voter changes the integrated numerator by at most `1/n`. -/
theorem biasedNumerator_delete_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [DecidableEq V] [Fintype C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (v : V) [Fintype {u : V // u ≠ v}]
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ v} :=
      Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
    |biasedNumerator (Profile.delete sigma v) p x - biasedNumerator sigma p x| ≤
      1 / (Fintype.card V : ℝ) := by
  letI : Nonempty {u : V // u ≠ v} :=
    Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
  rw [biasedNumerator_eq_finiteAverage_voterContribution,
    biasedNumerator_eq_finiteAverage_voterContribution, abs_sub_comm]
  simpa [voterNumeratorContribution, Profile.delete] using
    finiteAverage_delete_le v (voterNumeratorContribution sigma p x) hV
      (fun voter ↦ ⟨voterNumeratorContribution_nonnegative sigma p x voter,
        voterNumeratorContribution_le_one sigma p x voter⟩)

/-- Deleting one voter changes the integrated denominator by at most `1/n`. -/
theorem biasedDenominator_delete_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [DecidableEq V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C)
    (v : V) [Fintype {u : V // u ≠ v}]
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ v} :=
      Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
    |biasedDenominator (Profile.delete sigma v) x - biasedDenominator sigma x| ≤
      1 / (Fintype.card V : ℝ) := by
  letI : Nonempty {u : V // u ≠ v} :=
    Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
  rw [biasedDenominator_eq_finiteAverage_voterGap,
    biasedDenominator_eq_finiteAverage_voterGap, abs_sub_comm]
  simpa [voterGap, pairGap, Profile.RanksAbove, Profile.delete] using
    finiteAverage_delete_le v (voterGap sigma x) hV
      (fun voter ↦ ⟨voterGap_nonnegative sigma x voter,
        voterGap_le_one sigma x voter⟩)

/-- Replacing one voter's order changes the integrated numerator by at most
`1/n`. -/
theorem biasedNumerator_replacement_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [DecidableEq V] [Fintype C]
    {sigma tau : Profile V C} (p : Lottery C) (x : NormalizedVector C)
    (h : Profile.ReplacementAdjacent sigma tau) :
    |biasedNumerator tau p x - biasedNumerator sigma p x| ≤
      1 / (Fintype.card V : ℝ) := by
  obtain ⟨v, _hne, hsame⟩ := h
  rw [biasedNumerator_eq_finiteAverage_voterContribution,
    biasedNumerator_eq_finiteAverage_voterContribution, abs_sub_comm]
  exact finiteAverage_replacement_le v
    (voterNumeratorContribution sigma p x)
    (voterNumeratorContribution tau p x) Fintype.card_pos
    (fun voter ↦ ⟨voterNumeratorContribution_nonnegative sigma p x voter,
      voterNumeratorContribution_le_one sigma p x voter⟩)
    (fun voter ↦ ⟨voterNumeratorContribution_nonnegative tau p x voter,
      voterNumeratorContribution_le_one tau p x voter⟩)
    (fun voter hv ↦
      voterNumeratorContribution_congr_profile_at (hsame voter hv) p x)

/-- Replacing one voter's order changes the integrated denominator by at most
`1/n`. -/
theorem biasedDenominator_replacement_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [DecidableEq V] [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} (x : NormalizedVector C)
    (h : Profile.ReplacementAdjacent sigma tau) :
    |biasedDenominator tau x - biasedDenominator sigma x| ≤
      1 / (Fintype.card V : ℝ) := by
  obtain ⟨v, _hne, hsame⟩ := h
  rw [biasedDenominator_eq_finiteAverage_voterGap,
    biasedDenominator_eq_finiteAverage_voterGap, abs_sub_comm]
  exact finiteAverage_replacement_le v (voterGap sigma x) (voterGap tau x)
    Fintype.card_pos
    (fun voter ↦ ⟨voterGap_nonnegative sigma x voter,
      voterGap_le_one sigma x voter⟩)
    (fun voter ↦ ⟨voterGap_nonnegative tau x voter,
      voterGap_le_one tau x voter⟩)
    (fun voter hv ↦ voterGap_congr_profile_at (hsame voter hv) x)

/-- The additive perturbation condition in
`eq:local-profile-average-drift`, restricted exactly as in the manuscript to
support-normalized vectors. -/
def LocalListAverageDrift
    {V : Type u} {W : Type u'} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (tau : Profile W C)
    (L : KList K C) (hK : 0 < K) (Delta : ℝ) : Prop :=
  ∀ x ∈ ListSupportNormalized L hK,
    |biasedNumerator tau (KList.toLottery L hK) x -
        biasedNumerator sigma (KList.toLottery L hK) x| ≤ Delta ∧
      |biasedDenominator tau x - biasedDenominator sigma x| ≤ Delta

/-- `eq:local-profile-average-drift` for deletion. -/
theorem localListAverageDrift_delete
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 0 < K)
    (v : V) [Fintype {u : V // u ≠ v}]
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ v} :=
      Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
    LocalListAverageDrift sigma (Profile.delete sigma v) L hK
      (1 / (Fintype.card V : ℝ)) := by
  letI : Nonempty {u : V // u ≠ v} :=
    Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
  intro x _hx
  exact ⟨biasedNumerator_delete_le sigma (KList.toLottery L hK) x v hV,
    biasedDenominator_delete_le sigma x v hV⟩

/-- `eq:local-profile-average-drift` for replacement. -/
theorem localListAverageDrift_replacement
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} (L : KList K C) (hK : 0 < K)
    (h : Profile.ReplacementAdjacent sigma tau) :
    LocalListAverageDrift sigma tau L hK
      (1 / (Fintype.card V : ℝ)) := by
  intro x _hx
  exact ⟨biasedNumerator_replacement_le (KList.toLottery L hK) x h,
    biasedDenominator_replacement_le x h⟩

/-- The one-voter deletion and replacement instances asserted immediately
after `eq:local-profile-average-drift`.  Deletion keeps the voter subtype
`{u // u ≠ v}`, and in both cases the perturbation is exactly `1 / |V|`. -/
theorem oneVoterLocalListAverageDrift
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 0 < K) :
    (∀ tau : Profile V C, Profile.ReplacementAdjacent sigma tau →
      LocalListAverageDrift sigma tau L hK
        (1 / (Fintype.card V : ℝ))) ∧
      (∀ (v : V) (hV : 2 ≤ Fintype.card V),
        letI : DecidableEq V := Classical.decEq V
        letI : Fintype {u : V // u ≠ v} := Fintype.ofFinite _
        letI : Nonempty {u : V // u ≠ v} :=
          Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
        LocalListAverageDrift sigma (Profile.delete sigma v) L hK
          (1 / (Fintype.card V : ℝ))) := by
  constructor
  · intro tau hadj
    classical
    exact localListAverageDrift_replacement L hK hadj
  · intro v hV
    letI : DecidableEq V := Classical.decEq V
    letI : Fintype {u : V // u ≠ v} := Fintype.ofFinite _
    letI : Nonempty {u : V // u ≠ v} :=
      Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
    exact localListAverageDrift_delete sigma L hK v hV

/-- If a support candidate has coordinate one, its cutoff plus the maximum
voter gap is at least one. -/
theorem ellCutoff_add_voterGap_ge_one
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    (sigma : Profile V C) (x : NormalizedVector C)
    (voter : V) (c : C) (hxc : x c = 1) :
    1 ≤ ellCutoff sigma x voter c + voterGap sigma x voter := by
  obtain ⟨b, hb, hcut⟩ := exists_badCandidate_eq_ellCutoff sigma x voter c
  by_cases hbc : b = c
  · rw [hcut, hbc, hxc]
    exact le_add_of_nonneg_right (voterGap_nonnegative sigma x voter)
  · have hnot : ¬Profile.RanksAbove sigma voter b c :=
      (mem_badCandidates_iff sigma voter c b).mp hb
    have hcb : Profile.RanksAbove sigma voter c b := by
      change (sigma voter).toLT.lt c b
      letI : LinearOrder C := sigma voter
      exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hbc)
    have hpair : pairGap sigma x voter (c, b) = 1 - x b := by
      simp [pairGap, hcb, hxc, max_eq_left (sub_nonneg.mpr (x.le_one b))]
    have hgap := pairGap_le_voterGap sigma x voter c b
    rw [hpair] at hgap
    rw [hcut]
    linarith

/-- Pointwise form of the coverage estimate used in the denominator proof. -/
theorem listCoverage_pointwise
    {V : Type u} {C : Type v} [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (voter : V) (c : C) (hxc : x c = 1) :
    Lottery.realMass p c ≤
      voterNumeratorContribution sigma p x voter +
        Lottery.realMass p c * voterGap sigma x voter := by
  have hterm : Lottery.realMass p c * ellCutoff sigma x voter c ≤
      voterNumeratorContribution sigma p x voter := by
    unfold voterNumeratorContribution
    exact Finset.single_le_sum
      (fun j _hj ↦ mul_nonneg (Lottery.realMass_nonneg p j)
        (ellCutoff_nonnegative sigma x voter j))
      (Finset.mem_univ c)
  have hcoverage := ellCutoff_add_voterGap_ge_one sigma x voter c hxc
  have hw := Lottery.realMass_nonneg p c
  nlinarith [mul_le_mul_of_nonneg_left hcoverage hw]

/-- Integrated coverage estimate.  This proves the stronger lower bound `w`
and hence the manuscript's displayed lower bound `w/2`. -/
theorem listCoverage_integrated
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (c : C) (hxc : x c = 1) :
    Lottery.realMass p c ≤
      biasedNumerator sigma p x +
        Lottery.realMass p c * biasedDenominator sigma x := by
  rw [biasedNumerator_eq_finiteAverage_voterContribution,
    biasedDenominator_eq_finiteAverage_voterGap]
  unfold finiteAverage
  have hsum :
      (∑ _voter : V, Lottery.realMass p c) ≤
        ∑ voter : V,
          (voterNumeratorContribution sigma p x voter +
            Lottery.realMass p c * voterGap sigma x voter) :=
    Finset.sum_le_sum fun voter _hv ↦
      listCoverage_pointwise sigma p x voter c hxc
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Fintype.card V))
  have hdiv' : Lottery.realMass p c ≤
      ((∑ voter : V, voterNumeratorContribution sigma p x voter) +
        ∑ voter : V, Lottery.realMass p c * voterGap sigma x voter) /
          (Fintype.card V : ℝ) := by
    simpa [Finset.sum_add_distrib, hcard] using hdiv
  calc
    Lottery.realMass p c ≤
        ((∑ voter : V, voterNumeratorContribution sigma p x voter) +
          ∑ voter : V, Lottery.realMass p c * voterGap sigma x voter) /
            (Fintype.card V : ℝ) := hdiv'
    _ = (∑ voter : V, voterNumeratorContribution sigma p x voter) /
          (Fintype.card V : ℝ) +
        Lottery.realMass p c *
          ((∑ voter : V, voterGap sigma x voter) / (Fintype.card V : ℝ)) := by
      rw [← Finset.mul_sum]
      ring

/-- The exact `w/2` coverage inequality used by
`lem:denominator-lower-bound`. -/
theorem listCoverage_half
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (c : C) (hxc : x c = 1) :
    Lottery.realMass p c / 2 ≤
      biasedNumerator sigma p x +
        Lottery.realMass p c * biasedDenominator sigma x := by
  exact (half_le_self (Lottery.realMass_nonneg p c)).trans
    (listCoverage_integrated sigma p x c hxc)

/-- `lem:denominator-lower-bound`, fixed-vector form. -/
theorem denominatorLowerBound
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 1 ≤ K)
    (x : NormalizedVector C) (hx : x ∈ ListSupportNormalized L hK)
    (D : ℝ) (hD : 0 ≤ D)
    (hratio : fixedVectorLambda sigma (KList.toLottery L hK) x ≤
      ENNReal.ofReal D) :
    1 / (2 * ((K : ℝ) * D + 1)) ≤ biasedDenominator sigma x := by
  obtain ⟨i, hi⟩ := (mem_ListSupportNormalized_iff L hK x).mp hx
  exact denominatorLowerBoundAlgebra K D
    (biasedNumerator sigma (KList.toLottery L hK) x)
    (biasedDenominator sigma x)
    (Lottery.realMass (KList.toLottery L hK) (L i))
    hK hD (biasedDenominator_nonnegative sigma x)
    (KList.one_div_card_le_realMass_toLottery_of_eq L hK i (L i) rfl)
    (listCoverage_half sigma (KList.toLottery L hK) x (L i) hi)
    hratio

/-- Final sentence of `lem:denominator-lower-bound`: a global list bound
supplies the fixed-vector hypothesis on every support-normalized vector. -/
theorem denominatorLowerBound_of_listLambda_le
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 1 ≤ K)
    (D : ℝ) (hD : 0 ≤ D)
    (hglobal : listLambda sigma L hK ≤ ENNReal.ofReal D)
    (x : NormalizedVector C) (hx : x ∈ ListSupportNormalized L hK) :
    1 / (2 * ((K : ℝ) * D + 1)) ≤ biasedDenominator sigma x := by
  apply denominatorLowerBound sigma L hK x hx D hD
  exact (le_iSup (fun y : NormalizedVector C ↦
    fixedVectorLambda sigma (KList.toLottery L hK) y) x).trans hglobal

/-- The explicit coefficient `A_K(t)` in
`prop:local-profile-ratio-change`. -/
def ratioChangeCoefficient (K : ℕ) (t : ℝ) : ℝ :=
  4 * (t + 1) * ((K : ℝ) * t + 1)

theorem ratioChangeCoefficient_nonnegative (K : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ratioChangeCoefficient K t := by
  unfold ratioChangeCoefficient
  positivity

/-- Fixed-vector quotient estimate underlying
`prop:local-profile-ratio-change`. -/
theorem fixedVectorRatioChange
    {V : Type u} {W : Type u'} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (tau : Profile W C)
    (L : KList K C) (hK : 1 ≤ K)
    (x : NormalizedVector C) (hx : x ∈ ListSupportNormalized L hK)
    (Lambda Delta : ℝ) (hLambda : 0 ≤ Lambda) (hDelta : 0 ≤ Delta)
    (hglobal : listLambda sigma L hK ≤ ENNReal.ofReal Lambda)
    (hsmall : Delta ≤ 1 / (4 * ((K : ℝ) * Lambda + 1)))
    (hLdrift : |biasedNumerator tau (KList.toLottery L hK) x -
        biasedNumerator sigma (KList.toLottery L hK) x| ≤ Delta)
    (hRdrift : |biasedDenominator tau x - biasedDenominator sigma x| ≤ Delta) :
    0 < biasedDenominator sigma x ∧
      0 < biasedDenominator tau x ∧
      |biasedNumerator tau (KList.toLottery L hK) x /
          biasedDenominator tau x -
        biasedNumerator sigma (KList.toLottery L hK) x /
          biasedDenominator sigma x| ≤
        ratioChangeCoefficient K Lambda * Delta := by
  have hRfloor := denominatorLowerBound_of_listLambda_le sigma L hK
    Lambda hLambda hglobal x hx
  have hfloorPos : 0 < 1 / (2 * ((K : ℝ) * Lambda + 1)) := by
    positivity
  have hRsigma : 0 < biasedDenominator sigma x := hfloorPos.trans_le hRfloor
  have hfixedLe : fixedVectorLambda sigma (KList.toLottery L hK) x ≤
      ENNReal.ofReal Lambda :=
    (le_iSup (fun y : NormalizedVector C ↦
      fixedVectorLambda sigma (KList.toLottery L hK) y) x).trans hglobal
  rw [fixedVectorLambda_of_pos_denominator sigma
    (KList.toLottery L hK) x hRsigma] at hfixedLe
  have hquotient :
      biasedNumerator sigma (KList.toLottery L hK) x /
          biasedDenominator sigma x ≤ Lambda :=
    (ENNReal.ofReal_le_ofReal_iff hLambda).mp hfixedLe
  have hLratio : biasedNumerator sigma (KList.toLottery L hK) x ≤
      Lambda * biasedDenominator sigma x :=
    (div_le_iff₀ hRsigma).mp hquotient
  have hperturb := ratioPerturbationWithListDenominator K Lambda
    (biasedNumerator sigma (KList.toLottery L hK) x)
    (biasedDenominator sigma x)
    (biasedNumerator tau (KList.toLottery L hK) x)
    (biasedDenominator tau x) Delta hK hLambda
    (biasedNumerator_nonnegative sigma (KList.toLottery L hK) x)
    hRfloor hLratio hDelta hsmall hLdrift hRdrift
  exact ⟨hRsigma, hperturb.1, by simpa [ratioChangeCoefficient] using hperturb.2⟩

/-- The additive drift condition is symmetric in the two profiles. -/
theorem LocalListAverageDrift.symm
    {V : Type u} {W : Type u'} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    [Fintype C] [Nonempty C]
    {sigma : Profile V C} {tau : Profile W C}
    {L : KList K C} {hK : 0 < K} {Delta : ℝ}
    (h : LocalListAverageDrift sigma tau L hK Delta) :
    LocalListAverageDrift tau sigma L hK Delta := by
  intro x hx
  obtain ⟨hL, hR⟩ := h x hx
  exact ⟨by simpa [abs_sub_comm] using hL,
    by simpa [abs_sub_comm] using hR⟩

/-- ENNReal form of the pointwise quotient perturbation bound. -/
theorem fixedVectorLambdaChangeBounds
    {V : Type u} {W : Type u'} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (tau : Profile W C)
    (L : KList K C) (hK : 1 ≤ K)
    (x : NormalizedVector C) (hx : x ∈ ListSupportNormalized L hK)
    (Lambda Delta : ℝ) (hLambda : 0 ≤ Lambda) (hDelta : 0 ≤ Delta)
    (hglobal : listLambda sigma L hK ≤ ENNReal.ofReal Lambda)
    (hsmall : Delta ≤ 1 / (4 * ((K : ℝ) * Lambda + 1)))
    (hLdrift : |biasedNumerator tau (KList.toLottery L hK) x -
        biasedNumerator sigma (KList.toLottery L hK) x| ≤ Delta)
    (hRdrift : |biasedDenominator tau x - biasedDenominator sigma x| ≤ Delta) :
    fixedVectorLambda tau (KList.toLottery L hK) x ≤
        fixedVectorLambda sigma (KList.toLottery L hK) x +
          ENNReal.ofReal (ratioChangeCoefficient K Lambda * Delta) ∧
      fixedVectorLambda sigma (KList.toLottery L hK) x ≤
        fixedVectorLambda tau (KList.toLottery L hK) x +
          ENNReal.ofReal (ratioChangeCoefficient K Lambda * Delta) := by
  obtain ⟨hRsigma, hRtau, habs⟩ := fixedVectorRatioChange sigma tau L hK x hx
    Lambda Delta hLambda hDelta hglobal hsmall hLdrift hRdrift
  let qSigma := biasedNumerator sigma (KList.toLottery L hK) x /
    biasedDenominator sigma x
  let qTau := biasedNumerator tau (KList.toLottery L hK) x /
    biasedDenominator tau x
  let B := ratioChangeCoefficient K Lambda * Delta
  have hB : 0 ≤ B := mul_nonneg (ratioChangeCoefficient_nonnegative K hLambda) hDelta
  have hqSigma : 0 ≤ qSigma := div_nonneg
    (biasedNumerator_nonnegative sigma (KList.toLottery L hK) x) hRsigma.le
  have hqTau : 0 ≤ qTau := div_nonneg
    (biasedNumerator_nonnegative tau (KList.toLottery L hK) x) hRtau.le
  have habs' : |qTau - qSigma| ≤ B := by
    exact habs
  have hforward : qTau ≤ qSigma + B := by
    linarith [le_abs_self (qTau - qSigma)]
  have hreverse : qSigma ≤ qTau + B := by
    have habsReverse : |qSigma - qTau| ≤ B := by
      simpa [abs_sub_comm] using habs'
    linarith [le_abs_self (qSigma - qTau)]
  rw [fixedVectorLambda_of_pos_denominator sigma
      (KList.toLottery L hK) x hRsigma,
    fixedVectorLambda_of_pos_denominator tau
      (KList.toLottery L hK) x hRtau]
  constructor
  · calc
      ENNReal.ofReal qTau ≤ ENNReal.ofReal (qSigma + B) :=
        ENNReal.ofReal_le_ofReal hforward
      _ = ENNReal.ofReal qSigma + ENNReal.ofReal B :=
        ENNReal.ofReal_add hqSigma hB
  · calc
      ENNReal.ofReal qSigma ≤ ENNReal.ofReal (qTau + B) :=
        ENNReal.ofReal_le_ofReal hreverse
      _ = ENNReal.ofReal qTau + ENNReal.ofReal B :=
        ENNReal.ofReal_add hqTau hB

/-- First implication of `prop:local-profile-ratio-change`, including
finiteness of the perturbed list energy. -/
theorem localProfileRatioChange
    {V : Type u} {W : Type u'} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (tau : Profile W C)
    (L : KList K C) (hK : 1 ≤ K) (Delta : ℝ)
    (hDelta : 0 < Delta)
    (hdrift : LocalListAverageDrift sigma tau L hK Delta)
    (hfinite : listLambda sigma L hK ≠ ⊤)
    (hsmall : Delta ≤
      1 / (4 * ((K : ℝ) * (listLambda sigma L hK).toReal + 1))) :
    listLambda tau L hK ≠ ⊤ ∧
      |(listLambda tau L hK).toReal - (listLambda sigma L hK).toReal| ≤
        ratioChangeCoefficient K (listLambda sigma L hK).toReal * Delta := by
  let Lambda := (listLambda sigma L hK).toReal
  let B := ratioChangeCoefficient K Lambda * Delta
  have hLambda : 0 ≤ Lambda := ENNReal.toReal_nonneg
  have hDelta0 : 0 ≤ Delta := hDelta.le
  have hB : 0 ≤ B :=
    mul_nonneg (ratioChangeCoefficient_nonnegative K hLambda) hDelta0
  have hglobalEq : listLambda sigma L hK = ENNReal.ofReal Lambda := by
    exact (ENNReal.ofReal_toReal hfinite).symm
  have hpoint : ∀ x : ListSupportNormalized L hK,
      fixedVectorLambda tau (KList.toLottery L hK) x.1 ≤
          fixedVectorLambda sigma (KList.toLottery L hK) x.1 + ENNReal.ofReal B ∧
        fixedVectorLambda sigma (KList.toLottery L hK) x.1 ≤
          fixedVectorLambda tau (KList.toLottery L hK) x.1 + ENNReal.ofReal B := by
    intro x
    obtain ⟨hL, hR⟩ := hdrift x.1 x.2
    exact fixedVectorLambdaChangeBounds sigma tau L hK x.1 x.2
      Lambda Delta hLambda hDelta0 (by rw [hglobalEq]) hsmall hL hR
  have hTauLe : listLambda tau L hK ≤
      listLambda sigma L hK + ENNReal.ofReal B := by
    rw [supportNormalizedReduction tau L hK,
      supportNormalizedReduction sigma L hK]
    unfold listSupportNormalizedLambda supportNormalizedLambda
    apply iSup_le
    intro x
    exact (hpoint x).1.trans
      (add_le_add (le_iSup (fun y : ListSupportNormalized L hK ↦
        fixedVectorLambda sigma (KList.toLottery L hK) y.1) x) le_rfl)
  have hSigmaLe : listLambda sigma L hK ≤
      listLambda tau L hK + ENNReal.ofReal B := by
    rw [supportNormalizedReduction sigma L hK,
      supportNormalizedReduction tau L hK]
    unfold listSupportNormalizedLambda supportNormalizedLambda
    apply iSup_le
    intro x
    exact (hpoint x).2.trans
      (add_le_add (le_iSup (fun y : ListSupportNormalized L hK ↦
        fixedVectorLambda tau (KList.toLottery L hK) y.1) x) le_rfl)
  have hsumFinite : listLambda sigma L hK + ENNReal.ofReal B ≠ ⊤ := by
    simp [hfinite]
  have hTauFinite : listLambda tau L hK ≠ ⊤ :=
    ne_top_of_le_ne_top hsumFinite hTauLe
  have hTauReal : (listLambda tau L hK).toReal ≤
      (listLambda sigma L hK).toReal + B := by
    have h := ENNReal.toReal_mono hsumFinite hTauLe
    rw [ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB] at h
    exact h
  have hSigmaReal : (listLambda sigma L hK).toReal ≤
      (listLambda tau L hK).toReal + B := by
    have hsumTauFinite : listLambda tau L hK + ENNReal.ofReal B ≠ ⊤ := by
      simp [hTauFinite]
    have h := ENNReal.toReal_mono hsumTauFinite hSigmaLe
    rw [ENNReal.toReal_add hTauFinite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB] at h
    exact h
  refine ⟨hTauFinite, ?_⟩
  rw [abs_sub_le_iff]
  exact ⟨by simpa [B, Lambda, add_comm] using hTauReal,
    by simpa [B, Lambda, add_comm] using hSigmaReal⟩

/-- Symmetric implication in `prop:local-profile-ratio-change`. -/
theorem localProfileRatioChange_symmetric
    {V : Type u} {W : Type u'} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (tau : Profile W C)
    (L : KList K C) (hK : 1 ≤ K) (Delta : ℝ)
    (hDelta : 0 < Delta)
    (hdrift : LocalListAverageDrift sigma tau L hK Delta)
    (hfinite : listLambda tau L hK ≠ ⊤)
    (hsmall : Delta ≤
      1 / (4 * ((K : ℝ) * (listLambda tau L hK).toReal + 1))) :
    listLambda sigma L hK ≠ ⊤ ∧
      |(listLambda tau L hK).toReal - (listLambda sigma L hK).toReal| ≤
        ratioChangeCoefficient K (listLambda tau L hK).toReal * Delta := by
  obtain ⟨hSigmaFinite, hbound⟩ := localProfileRatioChange tau sigma L hK Delta
    hDelta hdrift.symm hfinite hsmall
  exact ⟨hSigmaFinite, by simpa [abs_sub_comm] using hbound⟩

/-- One-voter replacement instantiation of the first implication in
`prop:local-profile-ratio-change`. -/
theorem localProfileRatioChange_replacement
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} (L : KList K C) (hK : 1 ≤ K)
    (hadj : Profile.ReplacementAdjacent sigma tau)
    (hfinite : listLambda sigma L hK ≠ ⊤)
    (hsmall : 1 / (Fintype.card V : ℝ) ≤
      1 / (4 * ((K : ℝ) * (listLambda sigma L hK).toReal + 1))) :
    listLambda tau L hK ≠ ⊤ ∧
      |(listLambda tau L hK).toReal - (listLambda sigma L hK).toReal| ≤
        ratioChangeCoefficient K (listLambda sigma L hK).toReal /
          (Fintype.card V : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have h := localProfileRatioChange sigma tau L hK
    (1 / (Fintype.card V : ℝ)) (one_div_pos.mpr hcard)
    (localListAverageDrift_replacement L hK hadj) hfinite hsmall
  simpa [div_eq_mul_inv] using h

/-- One-voter replacement instantiation of the symmetric implication. -/
theorem localProfileRatioChange_replacement_symmetric
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype C] [Nonempty C]
    {sigma tau : Profile V C} (L : KList K C) (hK : 1 ≤ K)
    (hadj : Profile.ReplacementAdjacent sigma tau)
    (hfinite : listLambda tau L hK ≠ ⊤)
    (hsmall : 1 / (Fintype.card V : ℝ) ≤
      1 / (4 * ((K : ℝ) * (listLambda tau L hK).toReal + 1))) :
    listLambda sigma L hK ≠ ⊤ ∧
      |(listLambda tau L hK).toReal - (listLambda sigma L hK).toReal| ≤
        ratioChangeCoefficient K (listLambda tau L hK).toReal /
          (Fintype.card V : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have h := localProfileRatioChange_symmetric sigma tau L hK
    (1 / (Fintype.card V : ℝ)) (one_div_pos.mpr hcard)
    (localListAverageDrift_replacement L hK hadj) hfinite hsmall
  simpa [div_eq_mul_inv] using h

/-- One-voter deletion instantiation of the first implication.  The remaining
voters are the subtype `{u // u ≠ v}`. -/
theorem localProfileRatioChange_delete
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 1 ≤ K)
    (v : V) [Fintype {u : V // u ≠ v}]
    (hV : 2 ≤ Fintype.card V)
    (hfinite : listLambda sigma L hK ≠ ⊤)
    (hsmall : 1 / (Fintype.card V : ℝ) ≤
      1 / (4 * ((K : ℝ) * (listLambda sigma L hK).toReal + 1))) :
    letI : Nonempty {u : V // u ≠ v} :=
      Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
    listLambda (Profile.delete sigma v) L hK ≠ ⊤ ∧
      |(listLambda (Profile.delete sigma v) L hK).toReal -
          (listLambda sigma L hK).toReal| ≤
        ratioChangeCoefficient K (listLambda sigma L hK).toReal /
          (Fintype.card V : ℝ) := by
  letI : Nonempty {u : V // u ≠ v} :=
    Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hV)
  have h := localProfileRatioChange sigma (Profile.delete sigma v) L hK
    (1 / (Fintype.card V : ℝ)) (one_div_pos.mpr hcard)
    (localListAverageDrift_delete sigma L hK v hV) hfinite hsmall
  simpa [div_eq_mul_inv] using h

/-- One-voter deletion instantiation of the symmetric implication. -/
theorem localProfileRatioChange_delete_symmetric
    {V : Type u} {C : Type v} {K : ℕ}
    [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (L : KList K C) (hK : 1 ≤ K)
    (v : V) [Fintype {u : V // u ≠ v}]
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ v} :=
      Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
    listLambda (Profile.delete sigma v) L hK ≠ ⊤ →
      1 / (Fintype.card V : ℝ) ≤
        1 / (4 * ((K : ℝ) *
          (listLambda (Profile.delete sigma v) L hK).toReal + 1)) →
      listLambda sigma L hK ≠ ⊤ ∧
        |(listLambda (Profile.delete sigma v) L hK).toReal -
            (listLambda sigma L hK).toReal| ≤
          ratioChangeCoefficient K
            (listLambda (Profile.delete sigma v) L hK).toReal /
              (Fintype.card V : ℝ) := by
  letI : Nonempty {u : V // u ≠ v} :=
    Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
  intro hfinite hsmall
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hV)
  have h := localProfileRatioChange_symmetric sigma (Profile.delete sigma v) L hK
    (1 / (Fintype.card V : ℝ)) (one_div_pos.mpr hcard)
    (localListAverageDrift_delete sigma L hK v hV) hfinite hsmall
  simpa [div_eq_mul_inv] using h

end MetricVoting.BiasedMetric


