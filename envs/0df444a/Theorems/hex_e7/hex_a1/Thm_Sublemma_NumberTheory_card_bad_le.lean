-- Prove2me | Theorems.hex_e7.hex_a1.Thm_Sublemma_NumberTheory_card_bad_le
-- name    : Sublemma.NumberTheory.card_bad_le
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T16:15:49.869514+00:00
-- url     : https://prove2.me/theorems/e7a1f40d-c1d5-509f-a8b6-64228114cd55
-- title:
--   Counting non-smooth values via large prime divisors
-- statement:
--   Bounds the number of indices $x \in s$ with non-$y$-smooth $f(x) \le N$ by summing $|\{x \in s : p \mid f(x)\}|$ over primes $p \in (\lfloor y \rfloor, N]$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/NumberTheory/SmoothNumbers.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Interval
import Definitions.hex_8d.hex_96.Def_Sublemma_NumberTheory_IsSmooth

namespace Sublemma.NumberTheory
open scoped Classical in
lemma card_bad_le {α : Type*} (s : Finset α) (f : α → ℕ) (y : ℝ) {N : ℕ}
    (hf : ∀ x ∈ s, f x ≤ N) :
    (s.filter fun x => ¬ IsSmooth y (f x)).card ≤
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, (s.filter fun x => p ∣ f x).card := by sorry
end Sublemma.NumberTheory
