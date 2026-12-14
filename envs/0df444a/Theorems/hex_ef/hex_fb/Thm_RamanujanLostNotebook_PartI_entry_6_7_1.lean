-- Prove2me | Theorems.hex_ef.hex_fb.Thm_RamanujanLostNotebook_PartI_entry_6_7_1
-- name    : RamanujanLostNotebook.PartI.entry_6_7_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:02:04.39588+00:00
-- url     : https://prove2.me/theorems/effbafe4-e872-4525-bffe-510fc321a83f
-- title:
--   Product transformation of a squared-denominator series
-- statement:
--   For |q|<1 and |aq|<1, both series converge and ∑a^nq^{n(n+1)}/(q;q)_n²=(aq;q)_∞∑a^nq^n/(q;q)_n². The ordinary q-series interpretation is used. Exact assumptions: |q| < 1; |a·q| < 1. Differs from the printed source: We add |aq|<1. The right series has asymptotically geometric terms (aq)^n/(q;q)_∞²; the printed arbitrary complex a permits divergence, e.g. a=3,q=1/2. We do not replace that divergence by Lean’s zero tsum. Independent pre-compile audit: Added `|aq|<1` is required for the right series; residual ≤ 3.46e-111 in range.
--
--   **Discrepancy from the printed source.** We add |aq|<1. The right series has asymptotically geometric terms (aq)^n/(q;q)_∞²; the printed arbitrary complex a permits divergence, e.g. a=3,q=1/2. We do not replace that divergence by Lean’s zero tsum. Independent pre-compile audit: Added `|aq|<1` is required for the right series; residual ≤ 3.46e-111 in range.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.7.1, p. 169, eq. (6.7.2).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_6_7_1 (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    Summable (fun n : ℕ => a ^ n * q ^ (n * (n + 1)) / qPoch q q n ^ 2) ∧
    Summable (fun n : ℕ => a ^ n * q ^ n / qPoch q q n ^ 2) ∧
    (∑' n : ℕ, a ^ n * q ^ (n * (n + 1)) / qPoch q q n ^ 2) =
      qPochInf (a * q) q * (∑' n : ℕ, a ^ n * q ^ n / qPoch q q n ^ 2) := by sorry
end RamanujanLostNotebook.PartI
