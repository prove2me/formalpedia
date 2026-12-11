-- Prove2me | Theorems.hex_e6.hex_8f.Thm_NazarovShcheglovaSharp_T36_n3_quadratic_pos
-- name    : NazarovShcheglovaSharp.T36_n3_quadratic_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:23:04.915671+00:00
-- url     : https://prove2.me/theorems/e68febe0-14a9-5fe8-80a0-23c54207ba6b
-- title:
--   T36 n3 quadratic pos: T36: Strict positivity of 34 D^2 - 128 D x + 138 x^2 for all D > 0, all x in Z
-- statement:
--   T36: Strict positivity of 34 D^2 - 128 D x + 138 x^2 for all D > 0, all x in Z.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NazarovShcheglovaSharp.T36_n3_quadratic_pos` from `src/lean/NazarovShcheglovaSharp.lean` (`ARR-2026-3BADM8NJY39VGA5B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nazarov-Shcheglova Conjecture for Sharp One-Dimensional Sobolev Inequalities: Complete L^2 and Second-Order Theory, Quantitative Stability, and the L^1 Cons", AIRR.SCIENCE record ARR-2026-3BADM8NJY39VGA5B, https://airr.science/papers/ARR-2026-3BADM8NJY39VGA5B/ — src/lean/NazarovShcheglovaSharp.lean#L501-L507

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem NazarovShcheglovaSharp.T36_n3_quadratic_pos (x D : Int) (hD : 0 < D) :
    0 < 34 * (D * D) - 128 * (D * x) + 138 * (x * x) := by sorry
