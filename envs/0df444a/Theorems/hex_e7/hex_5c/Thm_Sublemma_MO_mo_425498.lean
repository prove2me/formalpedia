-- Prove2me | Theorems.hex_e7.hex_5c.Thm_Sublemma_MO_mo_425498
-- name    : Sublemma.MO.mo_425498
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:48.308696+00:00
-- url     : https://prove2.me/theorems/e75c9091-1858-5ada-a8e0-4887168abffa
-- title:
--   The two diagonals have all the shadows of a unit square
-- statement:
--   # The two diagonals have all the shadows of a unit square
--
--   Source: https://mathoverflow.net/questions/425498
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   For every linear projection and every point of the square, some
--   point on one of the diagonals has the same projection. The two
--   diagonals also have smaller total length than the perimeter.
-- source:
--   https://mathoverflow.net/questions/425498

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_425498 :
    (∀ a b x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (u = v ∨ u+v = 1) ∧ a*u+b*v = a*x+b*y) ∧
    2*Real.sqrt 2 < 4 := by sorry
end Sublemma.MO
