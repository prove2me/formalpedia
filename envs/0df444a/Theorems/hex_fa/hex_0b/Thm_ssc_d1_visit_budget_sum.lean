-- Prove2me | Theorems.hex_fa.hex_0b.Thm_ssc_d1_visit_budget_sum
-- name    : ssc_d1_visit_budget_sum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:27.72134+00:00
-- url     : https://prove2.me/theorems/fa0baa35-5ee7-5d93-b920-ea91cfb754f4
-- title:
--   The streamed sum over every affordable bounded exponent vector
-- statement:
--   For any additive accumulator, the depth-first traversal computes exactly the sum of the callback over all bounded vectors whose total positive weight is strictly below the precision. It needs no access to tensor supports.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.5, streaming weighted sums. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration
import Mathlib.Algebra.BigOperators.Fin

theorem ssc_d1_visit_budget_sum {R : Type} [AddCommMonoid R] {n p : ℕ} (hp : 0 < p) (tiers : Fin n → ℕ)
    (f : List ℕ → R) :
    Ssc.D1.visitExponents (fun a xs => a + f xs) (List.ofFn tiers) (p-1) [] 0 =
      (Finset.univ.filter (fun x : Fin n → Fin (p+1) =>
        Finset.univ.sum (fun i => (tiers i+1)*(x i).val) < p)).sum
        (fun x => f (List.ofFn (fun i => (x i).val))) := by sorry
