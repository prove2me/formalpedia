-- Prove2me | solution 1 for QuartetCodes.qcode_eq_of_agreeOn
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T17:56:47.984155+00:00
-- url     : https://prove2.me/submissions/76cb38aa-5933-4a3d-9561-152027dec225

-- Sol generated from Combinatorics/QuartetCodes.lean
import Mathlib
import Definitions.hex_d5.hex_7d.Def_Combinatorics_Core
import Definitions.hex_d2.hex_5d.Def_Combinatorics_QuartetCodes
import Theorems.hex_d2.hex_38.Thm_QuartetCodes_code3_eq_zero_iff
import Theorems.hex_a1.hex_ea.Thm_QuartetCodes_pair_mem_restrict_catSystem
import Theorems.hex_2e.hex_1b.Thm_QuartetCodes_qcode_eq_one_iff_restrict
import Theorems.hex_ee.hex_fe.Thm_QuartetCodes_qcode_eq_two_iff_restrict

/-!
# Quartet signatures as ternary codes

A phylogenetic tree is encoded as a word in the ternary cube indexed by quadruples of leaves: each
four-leaf set admits exactly three resolved quartet types, recorded by `code3` and, for the
caterpillar with leaf order `π`, by `qcode π`.  Under this dictionary the catalog predicate
`AgreementSubtrees.AgreeOn` on a four-leaf set becomes *equality of a letter*
(`qcode_eq_of_agreeOn`), so "no common quartet" becomes "no constant coordinate" in a ternary code.

The file proves:

* the exact ternary balance `three_mul_qclass_card` — each of the three types is displayed by
  exactly one third of all leaf orders;
* the first-moment construction `exists_quartet_avoiding_family` and, via the bridge to split
  systems, the exponential lower bound `exponential_lower_bound`:
  `¬ IsAgreementThreshold (3^v) (4v+2) 4`;
* the explicit optimal five-leaf pair `not_isAgreementThreshold_five_two`;
* the adversarial collapse `card_le_three_of_pairwise_full_distance`: over a ternary alphabet a
  family at full Hamming distance has at most three members, so the weaker avoidance notion is
  genuinely needed.

-- !-- Lab Notes -- !--
## Hypothesis (Hypothesizer)
Quartet avoidance is a coding condition: if the ternary signatures of a family of trees never agree
in a coordinate, no four leaves carry a common quartet, and a random code should provide such
families with only logarithmically many trees per leaf.

## Experiment (Experimenter)
The first-moment computation is exact rather than asymptotic because the three quartet types are
exactly equinumerous under right translation by a transposition inside the quartet
(`qclass_card_eq_of_swap`): the probability that `m+1` random leaf orders agree on a fixed quartet
is exactly `3^{-m}`, and there are at most `n^4` ordered quadruples.

## Analysis (Analyst)
The union bound `n^4 < 3^m` costs one tree per `3^{1/4} ≈ 1.316` leaves.  The companion files show
the truth is nearer `1.7` per tree, so the loss is in the union bound, not in the encoding.

## Critique (Critic)
The bridge lemmas `qcode_eq_{zero,one,two}_iff_restrict` are stated in terms of the catalog's own
`restrict`, so the ternary letter is proved to record the actual restriction of the split system,
not a convenient surrogate; and `card_le_three_of_pairwise_full_distance` rules out the naive
"large minimum distance" reading of the conjecture.
-/

open Finset

open QuartetCodes





/-- The three code values of `Fin 3` are exhaustive. -/
lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide



/-! ## Caterpillar trees and their quartet signatures -/


variable {n : ℕ}










/-! ## The counting (first-moment) lower bound -/


variable {n k : ℕ}










/-! ## Bridge to the split-system language of `Combinatorics.Core` -/


open AgreementSubtrees

variable {n : ℕ}





/-- The quartet type of a caterpillar is read off from its restricted split system. -/
lemma qcode_eq_zero_iff_restrict {π : Equiv.Perm (Fin n)} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    qcode π a b c d = 0 ↔
      (({a, b} : Finset (Fin n)) ∈ AgreementSubtrees.restrict (catSystem π) {a, b, c, d} ∨
        ({c, d} : Finset (Fin n)) ∈ AgreementSubtrees.restrict (catSystem π) {a, b, c, d}) := by
  have hset : ({c, d, a, b} : Finset (Fin n)) = {a, b, c, d} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [qcode, code3_eq_zero_iff, pair_mem_restrict_catSystem hac had hbc hbd,
    show (AgreementSubtrees.restrict (catSystem π) ({a, b, c, d} : Finset (Fin n)))
      = AgreementSubtrees.restrict (catSystem π) ({c, d, a, b} : Finset (Fin n)) by rw [hset],
    pair_mem_restrict_catSystem (Ne.symm hac) (Ne.symm hbc) (Ne.symm had) (Ne.symm hbd)]









/-! ## Adversarial check: pure distance in ternary signature space is too weak -/





open QuartetCodes in
theorem solution{π ρ : Equiv.Perm (Fin n)} {a b c d : Fin n} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : AgreeOn (catSystem π) (catSystem ρ) {a, b, c, d}) :
    qcode π a b c d = qcode ρ a b c d := by
  have hR : AgreementSubtrees.restrict (catSystem π) ({a, b, c, d} : Finset (Fin n))
      = AgreementSubtrees.restrict (catSystem ρ) ({a, b, c, d} : Finset (Fin n)) := h
  rcases fin3_cases (qcode π a b c d) with h0 | h0 | h0
  · rw [h0, eq_comm]
    exact (qcode_eq_zero_iff_restrict hac had hbc hbd).2
      (by rw [← hR]; exact (qcode_eq_zero_iff_restrict hac had hbc hbd).1 h0)
  · rw [h0, eq_comm]
    exact (qcode_eq_one_iff_restrict hab had hbc hcd).2
      (by rw [← hR]; exact (qcode_eq_one_iff_restrict hab had hbc hcd).1 h0)
  · rw [h0, eq_comm]
    exact (qcode_eq_two_iff_restrict hab hac had hbc hbd hcd).2
      (by rw [← hR]; exact (qcode_eq_two_iff_restrict hab hac had hbc hbd hcd).1 h0)
