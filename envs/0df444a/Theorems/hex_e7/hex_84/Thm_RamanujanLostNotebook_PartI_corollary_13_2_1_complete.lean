-- Prove2me | Theorems.hex_e7.hex_84.Thm_RamanujanLostNotebook_PartI_corollary_13_2_1_complete
-- name    : RamanujanLostNotebook.PartI.corollary_13_2_1_complete
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:06.280751+00:00
-- url     : https://prove2.me/theorems/e784f617-71ea-4443-b27b-cf4a09cf14fd
-- title:
--   The grid exhausts the polynomial zeros
-- statement:
--   All complex zeros of K_n are the n real selected zeros, and their derivatives are nonzero. Differs from the printed source: Corollary 13.2.1, p.288, prints the two interval endpoints in decreasing order. We reverse them, as already done in Section 13.3, p.289; this is our explicit correction of the interval notation. Independent pre-compile audit confirmation: at q=.2 the tested roots are -20.8565330651465 (n=3,i=1) and -607.750663953842 (n=4,i=2), with corrected interval margins 15.8565 and 482.751; the printed endpoint order gives negative margins. This supports the disclosed correction on p.288, not a proof of the universal zero claims.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Corollary 13.2.1, p.288, prints the two interval endpoints in decreasing order. We reverse them, as already done in Section 13.3, p.289; this is our explicit correction of the interval notation. Independent pre-compile audit confirmation: at q=.2 the tested roots are -20.8565330651465 (n=3,i=1) and -607.750663953842 (n=4,i=2), with corrected interval margins 15.8565 and 482.751; the printed endpoint order gives negative margins. This supports the disclosed correction on p.288, not a proof of the universal zero claims.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Corollary 13.2.1, p. 288.

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_36.hex_ab.Def_RamanujanLostNotebook_PartI_ch13_ch13K
import Definitions.hex_5e.hex_3a.Def_RamanujanLostNotebook_PartI_ch13_ch13KRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn

namespace RamanujanLostNotebook.PartI
theorem corollary_13_2_1_complete (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n : ℕ) :
    (∀ z : ℂ, ch13K (q : ℂ) n z = 0 ↔
      ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ z = (ch13KRoot q n i : ℂ)) ∧
    (∀ i : ℕ, 0 < i → i ≤ n → deriv (ch13K (q : ℂ) n) (ch13KRoot q n i : ℂ) ≠ 0) := by sorry
end RamanujanLostNotebook.PartI
