-- Prove2me | Definitions.hex_b4.hex_0f.Def_MetricVoting_Stability
-- name    : MetricVoting_Stability
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:21:58.591481+00:00
-- url     : https://prove2.me/theorems/b40feb1d-c764-5d22-bd02-3665b6943b73
-- title:
--   Stability of finite voter averages
-- statement:
--   This module isolates the elementary `1 / n` calculation used by
--   `eq:local-profile-average-drift`.  Voter deletion is indexed by the subtype of
--   voters different from the deleted voter, so no reindexing by `Fin (n - 1)` is
--   hidden in the statement.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Stability of finite voter averages

This module isolates the elementary `1 / n` calculation used by
`eq:local-profile-average-drift`.  Voter deletion is indexed by the subtype of
voters different from the deleted voter, so no reindexing by `Fin (n - 1)` is
hidden in the statement.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators Interval

open MeasureTheory

universe u

/-- The arithmetic mean of a real-valued function on a finite type. -/
noncomputable def finiteAverage {V : Type u} [Fintype V] (a : V → ℝ) : ℝ :=
  (∑ v, a v) / (Fintype.card V : ℝ)

/-- `eq:q-r-cover` (source line 456), isolated as the finite coverage fact
used in the denominator proof.  If every voter outside `Q` belongs to `R`,
then the two voter fractions have sum at least one. -/
theorem qRCover {V : Type u} [Fintype V] [Nonempty V]
    (Q R : Set V) (hcover : Qᶜ ⊆ R) :
    finiteAverage (Q.indicator fun _ ↦ (1 : ℝ)) +
        finiteAverage (R.indicator fun _ ↦ (1 : ℝ)) ≥ 1 := by
  classical
  have hpoint : ∀ v : V,
      1 ≤ Q.indicator (fun _ ↦ (1 : ℝ)) v +
        R.indicator (fun _ ↦ (1 : ℝ)) v := by
    intro v
    by_cases hvQ : v ∈ Q
    · rw [Set.indicator_of_mem hvQ]
      by_cases hvR : v ∈ R
      · rw [Set.indicator_of_mem hvR]
        norm_num
      · rw [Set.indicator_of_notMem hvR]
        norm_num
    · have hvR : v ∈ R := hcover (by simpa using hvQ)
      simp [Set.indicator_of_notMem hvQ, Set.indicator_of_mem hvR]
  have hsum : (Fintype.card V : ℝ) ≤
      (∑ v : V, Q.indicator (fun _ ↦ (1 : ℝ)) v) +
        ∑ v : V, R.indicator (fun _ ↦ (1 : ℝ)) v := by
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_le_sum fun v (_hv : v ∈ (Finset.univ : Finset V)) ↦ hpoint v)
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  rw [finiteAverage, finiteAverage, ← add_div]
  exact (le_div_iff₀ hcard).2 (by simpa using hsum)

/-- Removing one point leaves the subtype of points unequal to that point. -/
theorem card_subtype_ne {V : Type u} [Fintype V] [DecidableEq V]
    (v : V) [remainingFintype : Fintype {u : V // u ≠ v}] :
    Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
  have hremaining : remainingFintype =
      Subtype.fintype (fun u : V ↦ u ≠ v) := Subsingleton.elim _ _
  cases hremaining
  classical
  rw [Fintype.card_subtype_compl (fun u : V ↦ u = v)]
  simp

/-- A finite average of numbers in `[0,1]` again belongs to `[0,1]`. -/
theorem finiteAverage_mem_Icc {V : Type u} [Fintype V] (a : V → ℝ)
    (hV : 0 < Fintype.card V) (ha : ∀ v, a v ∈ Set.Icc (0 : ℝ) 1) :
    finiteAverage a ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun v _ ↦ (ha v).1) (by positivity)
  · change (∑ v, a v) / (Fintype.card V : ℝ) ≤ 1
    have hVreal : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
    rw [div_le_one hVreal]
    simpa using Finset.sum_le_sum (fun v _ ↦ (ha v).2)

/--
The exact deletion identity behind the manuscript's `1 / n` estimate.

The remaining voters are the subtype `{u // u ≠ v}`; no enumeration of that
subtype is chosen.
-/
theorem finiteAverage_delete_identity {V : Type u} [Fintype V] [DecidableEq V]
    (v : V) [remainingFintype : Fintype {u : V // u ≠ v}]
    (a : V → ℝ) (hV : 2 ≤ Fintype.card V) :
    finiteAverage a - finiteAverage (fun u : {u : V // u ≠ v} ↦ a u.1) =
      (a v - finiteAverage (fun u : {u : V // u ≠ v} ↦ a u.1)) /
        (Fintype.card V : ℝ) := by
  have hremaining : remainingFintype =
      Subtype.fintype (fun u : V ↦ u ≠ v) := Subsingleton.elim _ _
  cases hremaining
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hV))
  have hnm1 : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hV))
  rw [finiteAverage, finiteAverage, Fintype.sum_eq_add_sum_subtype_ne a v,
    card_subtype_ne]
  field_simp
  rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
  norm_num
  ring

/-- Deleting one of `n ≥ 2` terms in `[0,1]` changes their average by at most `1/n`. -/
theorem finiteAverage_delete_le {V : Type u} [Fintype V] [DecidableEq V]
    (v : V) [remainingFintype : Fintype {u : V // u ≠ v}]
    (a : V → ℝ) (hV : 2 ≤ Fintype.card V)
    (ha : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1) :
    |finiteAverage a - finiteAverage (fun u : {u : V // u ≠ v} ↦ a u.1)| ≤
      1 / (Fintype.card V : ℝ) := by
  have hcardRemaining : 0 < Fintype.card {u : V // u ≠ v} := by
    rw [card_subtype_ne]
    omega
  have hremaining := finiteAverage_mem_Icc (V := {u : V // u ≠ v})
    (fun u : {u : V // u ≠ v} ↦ a u.1) hcardRemaining (fun u ↦ ha u.1)
  have hav : a v ∈ Set.Icc (0 : ℝ) 1 := ha v
  have hdiff : |a v - finiteAverage (fun u : {u : V // u ≠ v} ↦ a u.1)| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hav.1, hav.2, hremaining.1, hremaining.2]
  have hVreal : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hV)
  rw [finiteAverage_delete_identity v a hV, abs_div, abs_of_nonneg hVreal.le]
  exact (div_le_div_iff_of_pos_right hVreal).2 hdiff

/-- If two functions agree off `v`, their sums differ only by their values at `v`. -/
theorem sum_sub_eq_single_sub {V : Type u} [Fintype V] [DecidableEq V]
    (v : V) (a b : V → ℝ) (hsame : ∀ u, u ≠ v → a u = b u) :
    (∑ u, a u) - ∑ u, b u = a v - b v := by
  rw [Fintype.sum_eq_add_sum_subtype_ne a v, Fintype.sum_eq_add_sum_subtype_ne b v]
  have hrest : (∑ u : {u : V // u ≠ v}, a u.1) = ∑ u : {u : V // u ≠ v}, b u.1 := by
    apply Finset.sum_congr rfl
    intro u _hu
    exact hsame u.1 u.2
  rw [hrest]
  ring

/-- The exact identity for changing one coordinate of a finite average. -/
theorem finiteAverage_replacement_identity {V : Type u} [Fintype V] [DecidableEq V]
    (v : V) (a b : V → ℝ) (hsame : ∀ u, u ≠ v → a u = b u) :
    finiteAverage a - finiteAverage b =
      (a v - b v) / (Fintype.card V : ℝ) := by
  unfold finiteAverage
  rw [div_sub_div_same, sum_sub_eq_single_sub v a b hsame]

/-- Replacing one of `n` terms in `[0,1]` changes their average by at most `1/n`. -/
theorem finiteAverage_replacement_le {V : Type u} [Fintype V] [DecidableEq V]
    (v : V) (a b : V → ℝ) (hV : 0 < Fintype.card V)
    (ha : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ u, b u ∈ Set.Icc (0 : ℝ) 1)
    (hsame : ∀ u, u ≠ v → a u = b u) :
    |finiteAverage a - finiteAverage b| ≤ 1 / (Fintype.card V : ℝ) := by
  have hdiff : |a v - b v| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [(ha v).1, (ha v).2, (hb v).1, (hb v).2]
  have hVreal : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
  rw [finiteAverage_replacement_identity v a b hsame, abs_div,
    abs_of_nonneg hVreal.le]
  exact (div_le_div_iff_of_pos_right hVreal).2 hdiff

/--
A nonnegative integrable function supported on the unit interval.  This bundles
the analytic facts satisfied by the threshold integrands in the manuscript.
-/
structure UnitIntervalIntegrand (f : ℝ → ℝ) : Prop where
  nonnegative : ∀ t, 0 ≤ f t
  integrable : Integrable f
  eq_zero_of_not_mem : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → f t = 0

/-- A pointwise drift bound on `[0,1]` integrates to the same drift bound. -/
theorem intervalIntegral_drift_le (n : ℕ) (hn : 0 < n) (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - g t| ≤ 1 / (n : ℝ)) :
    |(∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t| ≤ 1 / (n : ℝ) := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← intervalIntegral.integral_sub]
  · rw [← Real.norm_eq_abs]
    calc
      ‖∫ t in (0 : ℝ)..1, f t - g t‖ ≤
          (1 / (n : ℝ)) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ f t - g t) (C := 1 / (n : ℝ)) (a := 0) (b := 1) (by
            intro t ht
            apply hpoint t
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            exact ⟨ht.1.le, ht.2⟩)
      _ = 1 / (n : ℝ) := by norm_num [hnreal]
  · exact hf
  · exact hg

/--
Full-integral version of `intervalIntegral_drift_le`.  Compact support reduces
the integral to `[0,1]`, whose Lebesgue measure is exactly one.
-/
theorem integral_drift_le_of_unitIntervalIntegrand (n : ℕ) (hn : 0 < n)
    (f g : ℝ → ℝ) (hf : UnitIntervalIntegrand f) (hg : UnitIntervalIntegrand g)
    (hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - g t| ≤ 1 / (n : ℝ)) :
    |(∫ t, f t) - ∫ t, g t| ≤ 1 / (n : ℝ) := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsupp : ∫ t, f t - g t = ∫ t in Set.Icc (0 : ℝ) 1, f t - g t := by
    calc
      ∫ t, f t - g t =
          ∫ t, (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ f s - g s) t := by
            apply integral_congr_ae
            filter_upwards with t
            by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
            · simp [Set.indicator_of_mem ht]
            · simp [Set.indicator_of_notMem ht, hf.eq_zero_of_not_mem t ht,
                hg.eq_zero_of_not_mem t ht]
      _ = ∫ t in Set.Icc (0 : ℝ) 1, f t - g t :=
        integral_indicator measurableSet_Icc
  rw [← integral_sub hf.integrable hg.integrable, ← Real.norm_eq_abs, hsupp]
  calc
    ‖∫ t in Set.Icc (0 : ℝ) 1, f t - g t‖ ≤
        (1 / (n : ℝ)) * volume.real (Set.Icc (0 : ℝ) 1) := by
      apply norm_setIntegral_le_of_norm_le_const
      · rw [Real.volume_Icc]
        norm_num
      · intro t ht
        simpa [Real.norm_eq_abs] using hpoint t ht
    _ = 1 / (n : ℝ) := by
      rw [Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num [hnreal]

/--
All three elementary ingredients of `eq:local-profile-average-drift` for a
fixed finite voter type.
-/
structure LocalProfileAverageDriftFacts (V : Type u) [Fintype V] [DecidableEq V] : Prop where
  deletion : ∀ (v : V) [Fintype {u : V // u ≠ v}] (a : V → ℝ),
    2 ≤ Fintype.card V →
    (∀ u, a u ∈ Set.Icc (0 : ℝ) 1) →
    |finiteAverage a - finiteAverage (fun u : {u : V // u ≠ v} ↦ a u.1)| ≤
      1 / (Fintype.card V : ℝ)
  replacement : ∀ (v : V) (a b : V → ℝ), 0 < Fintype.card V →
    (∀ u, a u ∈ Set.Icc (0 : ℝ) 1) →
    (∀ u, b u ∈ Set.Icc (0 : ℝ) 1) →
    (∀ u, u ≠ v → a u = b u) →
    |finiteAverage a - finiteAverage b| ≤ 1 / (Fintype.card V : ℝ)
  integrated : ∀ (n : ℕ), 0 < n → ∀ (f g : ℝ → ℝ),
    UnitIntervalIntegrand f → UnitIntervalIntegrand g →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - g t| ≤ 1 / (n : ℝ)) →
    |(∫ t, f t) - ∫ t, g t| ≤ 1 / (n : ℝ)

/-- `eq:local-profile-average-drift` and the one-voter explanation following it. -/
theorem localProfileAverageDrift {V : Type u} [Fintype V] [DecidableEq V] :
    LocalProfileAverageDriftFacts V where
  deletion := finiteAverage_delete_le
  replacement := finiteAverage_replacement_le
  integrated := integral_drift_le_of_unitIntervalIntegrand

end MetricVoting


