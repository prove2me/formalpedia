-- Prove2me | solution 1 for Exchangeability.Util.abs_prod_sub_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:38:28.58362+00:00
-- url     : https://prove2.me/submissions/c280666c-7b1b-45ea-8046-e919046b3757

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

theorem solution {m : ℕ} (f g : Fin m → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∏ i, f i - ∏ i, g i| ≤ ∑ i, |f i - g i| := by
  have hprod (s : Finset (Fin m)) : |∏ i ∈ s, g i| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun i _ => abs_nonneg (g i)) (fun i _ => hg i)
  have hmain (s : Finset (Fin m)) :
      |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i - g i| := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      calc
        |f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i)| =
            |f a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) +
              (f a - g a) * (∏ i ∈ s, g i)| := by congr 1; ring
        _ ≤ |f a| * |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| +
              |f a - g a| * |∏ i ∈ s, g i| := by
          simpa only [abs_mul] using
            abs_add_le (f a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)))
              ((f a - g a) * (∏ i ∈ s, g i))
        _ ≤ 1 * (∑ i ∈ s, |f i - g i|) + |f a - g a| * 1 :=
          add_le_add (mul_le_mul (hf a) ih (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left (hprod s) (abs_nonneg _))
        _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring
  exact hmain Finset.univ
