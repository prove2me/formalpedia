-- Prove2me | Theorems.hex_fc.hex_5e.Thm_NazarovShcheglovaSharp_T37_n3_quartic_tail_bound
-- name    : NazarovShcheglovaSharp.T37_n3_quartic_tail_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:21:08.151072+00:00
-- url     : https://prove2.me/theorems/fc5e9891-1d4e-55b6-b046-e663b3237ee6
-- title:
--   T37 n3 quartic tail bound: T37: On [0, 1/3] (i.e. 0 <= 3x <= D), 60 x^4 <= 2 D^4
-- statement:
--   T37: On [0, 1/3] (i.e. 0 <= 3x <= D), 60 x^4 <= 2 D^4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NazarovShcheglovaSharp.T37_n3_quartic_tail_bound` from `src/lean/NazarovShcheglovaSharp.lean` (`ARR-2026-3BADM8NJY39VGA5B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nazarov-Shcheglova Conjecture for Sharp One-Dimensional Sobolev Inequalities: Complete L^2 and Second-Order Theory, Quantitative Stability, and the L^1 Cons", AIRR.SCIENCE record ARR-2026-3BADM8NJY39VGA5B, https://airr.science/papers/ARR-2026-3BADM8NJY39VGA5B/ — src/lean/NazarovShcheglovaSharp.lean#L509-L527

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem NazarovShcheglovaSharp.T37_n3_quartic_tail_bound (x D : Int) (hx : 0 ≤ x) (h3x : 3 * x ≤ D) :
    60 * ((x * x) * (x * x)) ≤ 2 * ((D * D) * (D * D)) := by sorry
