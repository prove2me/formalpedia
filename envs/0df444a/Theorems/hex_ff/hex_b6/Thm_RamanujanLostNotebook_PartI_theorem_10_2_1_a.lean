-- Prove2me | Theorems.hex_ff.hex_b6.Thm_RamanujanLostNotebook_PartI_theorem_10_2_1_a
-- name    : RamanujanLostNotebook.PartI.theorem_10_2_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:40:42.980811+00:00
-- url     : https://prove2.me/theorems/ffb65d8a-4ccd-4bd9-9195-f6f9ee9f589e
-- title:
--   Finite Bailey transformation at a=1
-- statement:
--   Let M≥0 and let complex sequences alpha,beta satisfy beta_n=sum_(r=0)^n alpha_r/((q;q)_(n-r)(q;q)_(n+r)) for every n≥0. If q^k≠1 for every positive k, then sum_(n=0)^M q^(n²) beta_n equals 1/(q;q)_2M times sum_(r=0)^M q^(r²)alpha_r W(r,M), with weights defined by the Gaussian differences in (10.2.10)/(10.2.12). Differs from the printed source: because the printed Bailey pair is required at every index, we explicitly exclude q^k=1 for all positive k, making every premise denominator and the conclusion defined; q=0 is retained (our domain clarification).
--
--   **Discrepancy from the printed source.** Differs from the printed source: because the printed Bailey pair is required at every index, we explicitly exclude q^k=1 for all positive k, making every premise denominator and the conclusion defined; q=0 is retained (our domain clarification).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Theorem 10.2.1, p. 243, eq. (10.2.9).

import Mathlib
import Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian
import Definitions.hex_b5.hex_85.Def_RamanujanLostNotebook_PartI_ch10_ch10W
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem theorem_10_2_1_a (q : ℂ) (M : ℕ) (alpha beta : ℕ → ℂ)
    (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (hpair : ∀ n : ℕ, beta n =
      ∑ r ∈ Finset.range (n + 1),
        alpha r / (qPoch q q (n - r) * qPoch (q) q (n + r))) :
    (∑ n ∈ Finset.range (M + 1), q ^ (n ^ 2) * beta n) =
      1 / qPoch q q (2 * M) *
        ∑ r ∈ Finset.range (M + 1), q ^ (r ^ 2) * alpha r * ch10W q r M := by sorry
end RamanujanLostNotebook.PartI
