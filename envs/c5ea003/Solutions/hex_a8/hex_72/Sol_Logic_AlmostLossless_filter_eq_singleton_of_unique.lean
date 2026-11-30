-- Prove2me | solution 1 for Logic.AlmostLossless.filter_eq_singleton_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-18T00:55:56.367064+00:00
-- url     : https://prove2.me/submissions/b5853f1f-996a-43e6-8613-b09fe8a48eab

-- Thm stub generated from Logic/AlmostLossless/Scheme.lean
import Mathlib
import Definitions.hex_95.hex_e7.Def_Logic_AlmostLossless_Core
import Definitions.hex_75.hex_97.Def_Logic_AlmostLossless_Hashing
import Definitions.hex_6a.hex_b9.Def_Logic_AlmostLossless_Scheme

/-!
# The Monte-Carlo compressor: hash-and-scan with uniqueness decoding

This file assembles the deliverable of the research thread: an explicit
almost-lossless compression scheme with

* an explicit **failure probability** bound (over the shared random seed and the
  source), see `AlmostLossless.avgFailProb_scanCode_le`;
* an explicit **decoder complexity** figure — the decoder is a single linear
  scan whose cost, counted in hash evaluations, is *exactly* the number of
  candidates it is handed (`AlmostLossless.scanWithCost_cost`), and for the
  bucketed instance the expected number of candidates is at most
  `1 + (|T|-1)/m₁` (`AlmostLossless.expected_bucket_size_le`);
* **no silent corruption**: `AlmostLossless.honest_scanCode` shows the decoder
  is honest *unconditionally* — for every seed, even a catastrophically bad one,
  and for every source word, typical or not.  The uniqueness test built into the
  scan plays the role of a checksum: two candidates means "abort", never a wrong
  answer.

The uniqueness (`ScanState`) decoder is what makes error detection free: the
decoder emits a word only if it is the *unique* candidate matching the received
hash, and the true word is always among the candidates, so an emitted word is
always the true word.
-/

open AlmostLossless

open Finset

/-! ## A cost-instrumented uniqueness scan -/


variable {S A M : Type*}

theorem solution{p : S → Bool} {s : S} :
    ∀ (L : List S), L.Nodup → s ∈ L → (∀ x ∈ L, p x = true → x = s) → p s = true →
      L.filter p = [s] := by
  intro L
  induction L with
  | nil => intro _ hs _ _; simp at hs
  | cons a L ih =>
    intro hnd hs huniq hps
    rw [List.nodup_cons] at hnd
    by_cases hpa : p a = true
    · have hae : a = s := huniq a (by simp) hpa
      subst hae
      rw [List.filter_cons_of_pos hpa]
      have hnil : L.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hpx
        exact hnd.1 (by rw [← huniq x (by simp [hx]) hpx] at *; exact hx)
      rw [hnil]
    · rw [List.filter_cons_of_neg (by simpa using hpa)]
      have hsL : s ∈ L := by
        rcases List.mem_cons.1 hs with h | h
        · exact absurd (h ▸ hps) hpa
        · exact h
      exact ih hnd.2 hsL (fun x hx => huniq x (by simp [hx])) hps
