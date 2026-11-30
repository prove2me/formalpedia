-- Prove2me | solution 1 for UniversalRedundancy.abs_eventGap_le_tvDist
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T02:24:32.571604+00:00
-- url     : https://prove2.me/submissions/7400bf75-baab-481f-813f-ea057fd03d2d

-- Sol generated from MachineLearning/TotalVariation/EventSup.lean
import Mathlib
import Definitions.hex_67.hex_6a.Def_MachineLearning_TotalVariation_EventSup
import Definitions.hex_ef.hex_3f.Def_MachineLearning_UniversalRedundancy_Rigidity
import Theorems.hex_36.hex_09.Thm_UniversalRedundancy_SourceClass_sum_posPart_eq_tvDist
import Theorems.hex_6b.hex_bf.Thm_UniversalRedundancy_eventGap_neg
import Theorems.hex_7a.hex_b0.Thm_UniversalRedundancy_tvDist_comm
/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Sharp normalization for total variation: the event-supremum characterization

The catalog already carries the *arithmetic* half of total variation: the file
`MachineLearning.UniversalRedundancy.Rigidity` defines

`d_TV(p, q) = (∑ₓ |p x − q x|) / 2`

and uses it to price universal codes.  What the catalog does **not** carry is
the *operational* half — the reason for the factor `1/2`.  This file supplies
it, in the sharp (attained) form:

`d_TV(p, q) = max_{A ⊆ X} (p(A) − q(A))`.

Everything downstream is then tight rather than off by the customary factor of
two that one gets from the lazy `ℓ¹` estimate
`|p(A) − q(A)| ≤ ∑ₓ |p x − q x| = 2 d_TV(p, q)`.

## Main results

* `eventGap_le_tvDist`, `abs_eventGap_le_tvDist` — every event is `d_TV`-bounded;
* `eventGap_sepEvent` — the Neyman–Pearson event `{q ≤ p}` attains the bound;
* `isGreatest_eventGap`, `tvDist_eq_sSup_eventGap`, `tvDist_eq_iSup_eventGap` —
  the supremum characterization, in `IsGreatest`, `sSup` and `⨆` form;
* `isGreatest_boolAdvantage`, `tvDist_eq_iSup_boolAdvantage` — the same statement
  read as the optimal advantage of a Boolean distinguisher;
* `abs_softAdvantage_le_tvDist` — randomized `[0,1]`-valued tests do no better
  than Boolean ones (the extreme points of the test polytope are deterministic);
* `abs_expectation_diff_le_osc_mul_tvDist` — the sharp bounded-difference form:
  `|E_p g − E_q g| ≤ (M − m)·d_TV` for `m ≤ g ≤ M`, with the sharpness witness
  `exists_expectation_diff_eq_osc_mul_tvDist`;
* `tvDist_lt_l1_of_ne` — the `ℓ¹` bound is *strictly* lossy whenever `p ≠ q`,
  quantifying exactly what the sharper normalization buys;
* `tvDist_le_one`, `tvDist_eq_zero_iff`, `tvDist_eq_one_iff_singular` — the range
  and the two rigid endpoints, now with operational readings.

## Application keywords

total variation, statistical distance, Neyman–Pearson, distinguishing advantage,
hypothesis testing, indistinguishability, sample complexity
-/


open Finset

open UniversalRedundancy

variable {X : Type*} [Fintype X]

/-! ## Events, gaps and the Neyman–Pearson event -/






omit [Fintype X] in
lemma eventGap_eq_sum (p q : X → ℝ) (A : Finset X) :
    eventGap p q A = ∑ x ∈ A, (p x - q x) := by
  simp [eventGap, eventProb, Finset.sum_sub_distrib]




/-! ## The bound and its attainment -/

/-- Every event is bounded by the total variation distance.  This is the sharp
version of the naive `ℓ¹` estimate: the right-hand side is `‖p − q‖₁ / 2`, not
`‖p − q‖₁`. -/
theorem eventGap_le_tvDist {p q : X → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (A : Finset X) : eventGap p q A ≤ tvDist p q := by
  rw [← SourceClass.sum_posPart_eq_tvDist hp hq, eventGap_eq_sum]
  calc ∑ x ∈ A, (p x - q x) ≤ ∑ x ∈ A, max (p x - q x) 0 :=
        Finset.sum_le_sum fun x _ => le_max_left _ _
    _ ≤ ∑ x, max (p x - q x) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun x _ _ => le_max_right _ _)






/-! ## Boolean distinguishers -/





/-! ## Randomized tests do not help -/


/-! ## The sharp bounded-difference (oscillation) bound -/



/-! ## Comparison with the crude `ℓ¹` bound -/




/-! ## Range and rigid endpoints -/





open UniversalRedundancy in
theorem solution{p q : X → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (A : Finset X) : |eventGap p q A| ≤ tvDist p q := by
  rcases abs_cases (eventGap p q A) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact eventGap_le_tvDist hp hq A
  · rw [h, eventGap_neg, tvDist_comm]
    exact eventGap_le_tvDist hq hp A
