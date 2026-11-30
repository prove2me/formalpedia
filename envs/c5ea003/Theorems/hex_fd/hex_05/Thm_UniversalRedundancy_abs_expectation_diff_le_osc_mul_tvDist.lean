-- Prove2me | Theorems.hex_fd.hex_05.Thm_UniversalRedundancy_abs_expectation_diff_le_osc_mul_tvDist
-- name    : UniversalRedundancy.abs_expectation_diff_le_osc_mul_tvDist
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T19:57:16.692692+00:00
-- url     : https://prove2.me/theorems/fd05ead9-914f-4deb-8c40-0db1f9a9bd7c
-- title:
--   Sharp Lipschitz form.
-- statement:
--   **Sharp Lipschitz form.**  For any observable `g` taking values in `[m, M]`,
--   the two laws disagree on its expectation by at most `(M − m)·d_TV(p, q)`.  With
--   `g` Boolean (`m = 0`, `M = 1`) this is exactly the event bound; with the crude
--   `ℓ¹` estimate one would only get `(M − m)·2·d_TV`.
--
--   ```lean
--   theorem UniversalRedundancy.abs_expectation_diff_le_osc_mul_tvDist{p q : X → ℝ} [Nonempty X]
--       (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) {g : X → ℝ} {m M : ℝ}
--       (hm : ∀ x, m ≤ g x) (hM : ∀ x, g x ≤ M) :
--       |∑ x, p x * g x - ∑ x, q x * g x| ≤ (M - m) * tvDist p q := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `MachineLearning/TotalVariation/EventSup.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/MachineLearning/TotalVariation/EventSup.lean#L217

-- Thm stub generated from MachineLearning/TotalVariation/EventSup.lean
import Mathlib
import Definitions.hex_67.hex_6a.Def_MachineLearning_TotalVariation_EventSup
import Definitions.hex_ef.hex_3f.Def_MachineLearning_UniversalRedundancy_Rigidity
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










/-! ## The bound and its attainment -/







/-! ## Boolean distinguishers -/





/-! ## Randomized tests do not help -/


/-! ## The sharp bounded-difference (oscillation) bound -/

theorem UniversalRedundancy.abs_expectation_diff_le_osc_mul_tvDist{p q : X → ℝ} [Nonempty X]
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) {g : X → ℝ} {m M : ℝ}
    (hm : ∀ x, m ≤ g x) (hM : ∀ x, g x ≤ M) :
    |∑ x, p x * g x - ∑ x, q x * g x| ≤ (M - m) * tvDist p q := by sorry
