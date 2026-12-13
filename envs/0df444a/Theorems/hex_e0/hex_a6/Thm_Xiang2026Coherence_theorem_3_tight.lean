-- Prove2me | Theorems.hex_e0.hex_a6.Thm_Xiang2026Coherence_theorem_3_tight
-- name    : Xiang2026Coherence.theorem_3_tight
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:23.158233+00:00
-- url     : https://prove2.me/theorems/e0a617cd-5ba2-5368-ba90-6ea7a1b65a90
-- title:
--   Theorem 3 is tight for n ≥ 2
-- statement:
--   For n >= 2 there are γ and product distributions with witness exactly 1/4.
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Theorem 3, tightness

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem theorem_3_tight (n : ℕ) (hn : 2 ≤ n) :
    ∃ (γ : ℝ) (x y : Fin n → ℝ), 0 ≤ γ ∧ γ ≤ 1 ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ C n (twoBranch γ x y) = 1 / 4 := by
  sorry

end Xiang2026Coherence
