-- Prove2me | Theorems.hex_e4.hex_b9.Thm_RamanujanLostNotebook_PartII_entry_1_7_14
-- name    : RamanujanLostNotebook.PartII.entry_1_7_14
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:51.300298+00:00
-- url     : https://prove2.me/theorems/e4b9cdb6-ea5f-43d4-806c-36bd21a938ee
-- title:
--   Lebesgue series for a phi quotient
-- statement:
--   All analytic parameters are complex. Entry 1.7.14 (printed p. 38, PDF p. 49; notebook p. 34). For `‖q‖ < 1`, `∑_{n ≥ 0} (-1; q)_n q^{n(n+1)/2} / (q; q)_n = φ(-q^2) / φ(-q)`. The printed numerator symbol `(-1)_n` is the q-Pochhammer symbol `(-1; q)_n` (subscript, as in the proof's display (1.7.19)), not the power `(-1)^n`. No denominator hypothesis is added: `(q; q)_n` and `φ(-q)` cannot vanish for `‖q‖ < 1`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.14, p. 38, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_14 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-1) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) ∧
    (∑' n : ℕ, qPoch (-1) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) =
      thetaPhi (-(q ^ 2)) / thetaPhi (-q) := by sorry
end RamanujanLostNotebook.PartII
