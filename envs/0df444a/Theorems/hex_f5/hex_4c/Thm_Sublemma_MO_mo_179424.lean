-- Prove2me | Theorems.hex_f5.hex_4c.Thm_Sublemma_MO_mo_179424
-- name    : Sublemma.MO.mo_179424
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:52.335226+00:00
-- url     : https://prove2.me/theorems/f54c5648-0701-5ff4-a8d0-6098f185341b
-- title:
--   A no-three-collinear lattice set
-- statement:
--   # A no-three-collinear lattice set
--
--   For every prime p, the p points (x, x² mod p), 0 ≤ x < p, lie in the
--   integer grid [0,p-1]² and no three distinct points are collinear. This gives
--   a concrete lower-bound construction relevant to the question; for any
--   collinearity allowance at least two it is admissible.
--
--   Source: https://mathoverflow.net/questions/179424
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/179424

import Mathlib
import Definitions.hex_0b.hex_e3.Def_Sublemma_Rem_mo_179424

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_179424 : ∀ p : ℕ, Nat.Prime p → (points p).card = p ∧
    (∀ z ∈ points p, z.1 < p ∧ z.2 < p) ∧
    (∀ a ∈ points p, ∀ b ∈ points p, ∀ c ∈ points p,
      a ≠ b → b ≠ c → c ≠ a →
      (a.1 : ℤ) * ((b.2 : ℤ) - c.2) + (b.1 : ℤ) * ((c.2 : ℤ) - a.2) +
        (c.1 : ℤ) * ((a.2 : ℤ) - b.2) ≠ 0) := by sorry
end Sublemma.MO
