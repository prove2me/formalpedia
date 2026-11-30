-- Prove2me | solution 1 for Catalog.Probability.NeuralCoding.Temporal.card_trainsR_small
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T01:08:06.033819+00:00
-- url     : https://prove2.me/submissions/81336f84-abda-4291-9656-a258f382feeb

-- Sol generated from Probability/RefractoryGeneralized.lean
import Mathlib
import Definitions.hex_fb.hex_c1.Def_Probability_RefractoryGeneralized
import Theorems.hex_10.hex_57.Thm_Catalog_Probability_NeuralCoding_Temporal_trainsR_disjoint
/-
Copyright (c) 2025 Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Temporal codes with an `r`-bin refractory period

`RefractorySpikeTrains.lean` (in this directory) treats the case of an absolute refractory period of
one time bin: no two spikes in *adjacent* bins, giving the Fibonacci capacity
`fib (T + 2)`.  Real neurons have a refractory period spanning several bins.
This file develops the general case: a spike must be followed by at least `r`
silent bins (a spike in one of the last `r` bins of the window is allowed, the
window simply ends).

## Results

1. `okB` — the admissibility predicate for an `r`-bin refractory period, and
   `trainsR`, an explicit finset of admissible spike trains defined by the
   refractory recursion.
2. `mem_trainsR_iff` — the recursion is correct: `trainsR r n` is *exactly* the
   set of length-`n` binary words in which every spike is followed by `r`
   silent bins (or by the end of the window).
3. `card_trainsR_succ`, `card_trainsR_recursion` — the capacity recursion
   `c_r(n + r + 1) = c_r(n + r) + c_r(n)`, whose characteristic equation is
   `x ^ (r + 1) = x ^ r + 1`.
4. `card_trainsR_one` — for `r = 1` the capacity is `fib (n + 2)`, recovering
   the theorem of `RefractorySpikeTrains.lean` from the general recursion.
5. `card_trainsR_two_succ3` — for `r = 2` the capacity obeys
   `c(n + 3) = c(n + 2) + c(n)` (Narayana's cows, OEIS A000930).
6. `trainsR_antitone`, `card_trainsR_antitone` — a longer refractory period can
   only lose capacity.
7. `card_trainsR_le_pow`, `temporal_rate_le_general` — a general rate bound:
   over a window of `(r + 1) * m` bins the capacity is at most `(2 ^ r + 1) ^ m`.
8. `card_trainsR_two_le_pow`, `temporal_rate_two_le` — the sharper `r = 2` bound
   `c(3m) ≤ 4 ^ m`, i.e. at most `2/3` of a bit per time bin (against `4/5` for
   `r = 1` and `1` for the unconstrained channel): refractoriness strictly
   decreases the information rate.
9. `card_trainsR_ge` — a matching lower bound `n + 1 ≤ c_r(n)`, so the capacity
   is never trivial.
-/

open Catalog.Probability.NeuralCoding.Temporal

open Finset








theorem trainsR_zero (r : ℕ) : trainsR r 0 = {[]} := by rw [trainsR]

theorem trainsR_succ (r n : ℕ) :
    trainsR r (n + 1) =
      (trainsR r n).image (fun l => false :: l) ∪
        (if r ≤ n then
            (trainsR r (n - r)).image (fun l => true :: (List.replicate r false ++ l))
          else {true :: List.replicate n false}) := by rw [trainsR]



/-- **Capacity recursion.**  The number of admissible trains in `n + 1` bins is the
number in `n` bins (silent first bin) plus the number in `n - r` bins (a spike
followed by `r` forced silent bins), the second term degenerating to `1` when the
window is shorter than the refractory period. -/
theorem card_trainsR_succ (r n : ℕ) :
    (trainsR r (n + 1)).card =
      (trainsR r n).card + (if r ≤ n then (trainsR r (n - r)).card else 1) := by
  rw [trainsR_succ, Finset.card_union_of_disjoint (trainsR_disjoint r n),
    Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  by_cases hr : r ≤ n
  · rw [if_pos hr, if_pos hr,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  · rw [if_neg hr, if_neg hr, Finset.card_singleton]



























open Catalog.Probability.NeuralCoding.Temporal in
theorem solution(r : ℕ) : ∀ n : ℕ, n ≤ r → (trainsR r n).card = n + 1 := by
  intro n
  induction n with
  | zero => simp [trainsR_zero]
  | succ n ih =>
      intro hn
      have hr : ¬ r ≤ n := by omega
      rw [card_trainsR_succ, if_neg hr, ih (by omega)]
