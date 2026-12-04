-- Prove2me | Theorems.hex_dc.hex_80.Thm_LefebvreLemmas_comb_exists_dvd_pair_of_card_gt
-- name    : LefebvreLemmas.comb_exists_dvd_pair_of_card_gt
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:03.71473+00:00
-- url     : https://prove2.me/theorems/dc80eb8c-18b8-53ac-9e13-b52f2830d86d
-- title:
--   Dvd pair pigeonhole
-- statement:
--   If $S \subseteq \{1,\dots,2n\}$ and $|S| > n$, then there are distinct $a, b \in S$ with $a \mid b$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore
--   Classical: claim attributed to Erdős, Aigner and Ziegler, Proofs from THE BOOK, chapter "Pigeon-hole and double counting".

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_exists_dvd_pair_of_card_gt (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n)) (hcard : n < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ∣ b := by sorry
end LefebvreLemmas
