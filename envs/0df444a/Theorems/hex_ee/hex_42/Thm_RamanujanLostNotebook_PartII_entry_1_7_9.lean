-- Prove2me | Theorems.hex_ee.hex_42.Thm_RamanujanLostNotebook_PartII_entry_1_7_9
-- name    : RamanujanLostNotebook.PartII.entry_1_7_9
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:08.809108+00:00
-- url     : https://prove2.me/theorems/ee42590d-474e-456a-9be0-12322c32a735
-- title:
--   General theta from a Lambert series
-- statement:
--   All analytic parameters are complex. Entry 1.7.9 (printed p. 35, lost notebook p. 35). For `‖q‖ < 1`, `Σ_{n≥0} (-1)^n q^{n(n+1)/2} / ((q; q)_n (1 - q^{2n+1})) = f(q^3, q^5)`, with `f(a, b)` from (1.4.8) (`ramanujanTheta`). Summability of the series is part of the conclusion.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.9, p. 35, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_9 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * (1 - q ^ (2 * n + 1)))) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * (1 - q ^ (2 * n + 1)))) =
      ramanujanTheta (q ^ 3) (q ^ 5) := by sorry
end RamanujanLostNotebook.PartII
