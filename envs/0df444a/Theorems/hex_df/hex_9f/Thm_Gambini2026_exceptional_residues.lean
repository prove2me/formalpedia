-- Prove2me | Theorems.hex_df.hex_9f.Thm_Gambini2026_exceptional_residues
-- name    : Gambini2026.exceptional_residues
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:29:05.946727+00:00
-- url     : https://prove2.me/theorems/df9f9b13-f914-5ff5-b79b-5325a5a2d2fa
-- title:
--   The exceptional residues a = 23 and a = 18 modulo 37
-- statement:
--   Among 1 <= a <= 36, 36 + 29 a = 0 mod 37 only for a = 23, and 33 + 29 a = 0 mod 37 only for a = 18.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Section 4

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem exceptional_residues :
    (∀ a : ℕ, 1 ≤ a → a ≤ 36 → ((36 + 29 * a) % 37 = 0 ↔ a = 23)) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ 36 → ((33 + 29 * a) % 37 = 0 ↔ a = 18)) := by
  sorry

end Gambini2026
