-- Prove2me | Theorems.hex_dc.hex_6d.Thm_RamanujanLostNotebook_PartII_entry_1_7_2
-- name    : RamanujanLostNotebook.PartII.entry_1_7_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:02.906123+00:00
-- url     : https://prove2.me/theorems/dc6defaf-5f87-4ee3-b6b7-b8946f7693e4
-- title:
--   Mixed-base alternating transformation
-- statement:
--   Differs from the printed source: the printed statement divides by `b` and by `(aq; q^2)_{n+1}` and leaves implicit that these are nonzero; we add `hb0 : b ≠ 0` and `ha : ∀ j, a q^{2j+1} ≠ 1`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.7.2 (printed p. 29, lost notebook p. 5). For `‖q‖ < 1`, `‖b‖ < 1` and an arbitrary complex `a`, `Σ_{n≥0} (-1)^n (-q; q)_n (-aq/b; q)_n b^n / (aq; q^2)_{n+1} = Σ_{n≥0} (-1)^n (-aq/b; q)_n b^n q^{n(n+1)/2} / (-b; q)_{n+1}`. Both series converge (the left one geometrically in `b`); summability is part of the conclusion. `(-b; q)_{n+1}` is nonzero because `‖b q^k‖ < 1`.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement divides by `b` and by `(aq; q^2)_{n+1}` and leaves implicit that these are nonzero; we add `hb0 : b ≠ 0` and `ha : ∀ j, a q^{2j+1} ≠ 1`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.2, p. 29, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_2 (a b q : ℂ) (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ha : ∀ j : ℕ, a * q ^ (2 * j + 1) ≠ 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-q) q n * qPoch (-a * q / b) q n * b ^ n /
      qPoch (a * q) (q ^ 2) (n + 1)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-a * q / b) q n * b ^ n * q ^ (n * (n + 1) / 2) /
      qPoch (-b) q (n + 1)) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (-q) q n * qPoch (-a * q / b) q n * b ^ n /
        qPoch (a * q) (q ^ 2) (n + 1)) =
      (∑' n : ℕ, (-1 : ℂ) ^ n * qPoch (-a * q / b) q n * b ^ n * q ^ (n * (n + 1) / 2) /
        qPoch (-b) q (n + 1)) := by sorry
end RamanujanLostNotebook.PartII
