-- Prove2me | Theorems.hex_f5.hex_c3.Thm_RamanujanLostNotebook_PartII_entry_1_6_3
-- name    : RamanujanLostNotebook.PartII.entry_1_6_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:46.4943+00:00
-- url     : https://prove2.me/theorems/f5c33523-c9ff-454b-bfe2-a3df4a4b8674
-- title:
--   Alternating partial-theta transformation
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `1 + a q^{j+1}` (j ≥ 0) are nonzero; we add this as hypothesis `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.6.3 (printed p. 25 / PDF p. 36; lost notebook p. 28): for every complex `a` and `‖q‖ < 1`, `∑ (-1)^n a^n q^{n(n+1)/2} = ∑ (-1)^n (q;q^2)_n a^{2n} q^{n(n+1)}/(-aq;q)_{2n+1}`, both series converging.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `1 + a q^{j+1}` (j ≥ 0) are nonzero; we add this as hypothesis `ha`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.6.3, p. 25, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_1_6_3 (a q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ (2 * n) * q ^ (n * (n + 1)) /
      qPoch (-(a * q)) q (2 * n + 1)) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * a ^ (2 * n) * q ^ (n * (n + 1)) /
        qPoch (-(a * q)) q (2 * n + 1)) := by sorry
end RamanujanLostNotebook.PartII
