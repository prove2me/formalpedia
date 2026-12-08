-- Prove2me | Theorems.hex_fe.hex_a9.Thm_Prove2MeCompoundTrace_compound_trace_bounds
-- name    : Prove2MeCompoundTrace.compound_trace_bounds
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:54:42.092914+00:00
-- url     : https://prove2.me/theorems/fea95757-257e-5024-9b42-f39e7d42d24f
-- title:
--   Two-sided trace estimate with all degrees and powers
-- statement:
--   For every positive matrix order, every real entrywise nonnegative square matrix, and every integer power t ≥ 1, the sum of the traces of the t-th powers of all permanental compounds lies between n!/nⁿ and 2ⁿ times the maximum compound spectral radius to power t. [Original source](https://yair-lavi.com/mincs-list/problem-18/index.html) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/perron-root-permanental-compounds/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/perron-root-permanental-compounds/review-inequalities.md)
-- source:
--   Henryk Minc, Research problems: permanental compounds (1986), Problem 18; Solved Conjectures proof, equation (1), https://yair-lavi.com/mincs-list/problem-18/index.html

import Definitions.hex_71.hex_fb.Def_Prove2MeCompoundTrace

open Prove2MeCompoundTrace

open scoped BigOperators

theorem Prove2MeCompoundTrace.compound_trace_bounds {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (t : ℕ) (ht : 0 < t) :
    let r := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
      (fun k => spectralRadius (compound A k.val))
    let traces := ∑ k : Fin (n+1), Matrix.trace (compound A k.val ^ t)
    (n.factorial : ℝ) / (n : ℝ)^n * r^t ≤ traces ∧ traces ≤ (2 : ℝ)^n * r^t := by sorry
