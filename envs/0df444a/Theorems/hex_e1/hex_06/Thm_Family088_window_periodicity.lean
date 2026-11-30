-- Prove2me | Theorems.hex_e1.hex_06.Thm_Family088_window_periodicity
-- name    : Family088.window_periodicity
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T08:07:37.924921+00:00
-- url     : https://prove2.me/theorems/e106dc74-ace3-5600-a2ec-4a76a2bc8dab
-- title:
--   A finite window propagates a multiplicative period for bounded maximum recurrences
-- statement:
--   Let \(M\) and \(w\) be rational-valued sequences, and let \(B,D,P\) be nonnegative integers. For every \(n\ge B+D\), suppose \(M(n)\) is the maximum of zero and \(w(j)M(n-j)\) over the look-back distances \(1\le j\le D\).
--
--   Fix a nonnegative rational \(k\). If \(M(n+P)=kM(n)\) for each index in the initial window \(B\le n<B+D\), then the same identity holds for every \(n\ge B\).
--
--   This is the generic propagation lemma from Alexander Richard Towell's Family 088 simplex-product supplement, formalized with substantial OpenAI Codex assistance. It applies to the bounded recurrence itself. [Merged source and independent replay](https://github.com/piiiico/openai-math-counterexamples/pull/40).
-- source:
--   https://github.com/piiiico/openai-math-counterexamples/blob/b3db2646fd7d84180d2e8ab93dc295436c061496/rows/088/window_lean/lean/WindowPeriodicity.lean#L20-L47

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

theorem Family088.window_periodicity (weight M : ℕ → ℚ) (B D P : ℕ) (k : ℚ)
    (hk : 0 ≤ k)
    (hrec : ∀ n, B + D ≤ n → M n =
      ((List.range D).map fun j => weight (j + 1) * M (n - (j + 1))).foldr max 0)
    (hwindow : ∀ n, B ≤ n → n < B + D → M (n + P) = k * M n) :
    ∀ n, B ≤ n → M (n + P) = k * M n := by sorry
