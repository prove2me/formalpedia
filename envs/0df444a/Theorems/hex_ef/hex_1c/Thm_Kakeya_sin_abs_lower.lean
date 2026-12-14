-- Prove2me | Theorems.hex_ef.hex_1c.Thm_Kakeya_sin_abs_lower
-- name    : Kakeya.sin_abs_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:42:29.626584+00:00
-- url     : https://prove2.me/theorems/ef1c1c1d-4ad2-5224-af86-b4ab453d179b
-- title:
--   sin abs lower — The `|sin|` of the angle between two directions dominates `2·min(dd, N−dd)/N`, where `dd`
-- statement:
--   The `|sin|` of the angle between two directions dominates `2·min(dd, N−dd)/N`, where `dd`
--   is the (ordinary, non-circular) index distance.
--
--   **Formalization Note** This is the `Kakeya.sin_abs_lower` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Angle.lean`, lines 35–61. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib


open MeasureTheory Set

lemma Kakeya.sin_abs_lower {N : ℕ} (hN : 0 < N) {m : ℝ} (hm : |m| ≤ N) :
    2 * min |m| (N - |m|) / N ≤ |Real.sin (Real.pi * m / N)| := by sorry
