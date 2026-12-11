-- Prove2me | Theorems.hex_ea.hex_1c.Thm_NazarovShcheglovaSharp_T43_n3_alpha2_lt_quarter
-- name    : NazarovShcheglovaSharp.T43_n3_alpha2_lt_quarter
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:21:46.487106+00:00
-- url     : https://prove2.me/theorems/ea1c4f79-3407-5e82-8055-4b394a549427
-- title:
--   T43 n3 alpha2 lt quarter: T43: Exact n = 3 pure-rational bound on alpha_2 using ln(3) < 923/840 and ln(5) > 1609/1000:
-- statement:
--   T43: Exact n = 3 pure-rational bound on alpha_2 using ln(3) < 923/840 and ln(5) > 1609/1000:
--       (935/128)*(923/840) - (903/256)*(1609/1000) - 10957/5184 < 1/4!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NazarovShcheglovaSharp.T43_n3_alpha2_lt_quarter` from `src/lean/NazarovShcheglovaSharp.lean` (`ARR-2026-3BADM8NJY39VGA5B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nazarov-Shcheglova Conjecture for Sharp One-Dimensional Sobolev Inequalities: Complete L^2 and Second-Order Theory, Quantitative Stability, and the L^1 Cons", AIRR.SCIENCE record ARR-2026-3BADM8NJY39VGA5B, https://airr.science/papers/ARR-2026-3BADM8NJY39VGA5B/ — src/lean/NazarovShcheglovaSharp.lean#L589-L593

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem NazarovShcheglovaSharp.T43_n3_alpha2_lt_quarter :
    935 * 923 * 1350 < 903 * 1609 * 567 + 10957 * 28000 + 36288000 := by sorry
