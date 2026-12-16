-- Prove2me | Theorems.hex_fa.hex_ef.Thm_KarpovKarabekyan2026_exchange_lemma
-- name    : KarpovKarabekyan2026.exchange_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:15:03.098791+00:00
-- url     : https://prove2.me/theorems/faef1710-d563-5c64-8f34-46885aa68ad3
-- title:
--   Lemma 3 (two-ladder exchange): weights forming two overlapping ladders (open)
-- statement:
--   For α, β = 2 mod 4 with α + β = 2h there is a permutation κ of [2h] with odd displacements whose weights are the multiset sum of [x, x+α) and [y, y+β), x = (β+6)/4, y = x + α - h/2.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Lemma 3

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem exchange_lemma (α β h : ℕ) (hα : α % 4 = 2) (hβ : β % 4 = 2) (hsum : α + β = 2 * h) :
    ∃ κ : Equiv.Perm (Fin (2 * h)), (∀ t : Fin (2 * h), Odd (((t : ℕ) + 1) + ((κ t : ℕ) + 1))) ∧
      ∀ v : ℕ, (univ.filter (fun t : Fin (2 * h) =>
          (((t : ℕ) + 1) + ((κ t : ℕ) + 1) + 1) / 2 = v)).card =
        (if (β + 6) / 4 ≤ v ∧ v < (β + 6) / 4 + α then 1 else 0) +
        (if (β + 6) / 4 + α - h / 2 ≤ v ∧ v < (β + 6) / 4 + α - h / 2 + β then 1 else 0) := by
  sorry

end KarpovKarabekyan2026
