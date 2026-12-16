-- Prove2me | Theorems.hex_f6.hex_be.Thm_RamanujanLostNotebook_PartII_entry_4_2_4
-- name    : RamanujanLostNotebook.PartII.entry_4_2_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:42:03.577828+00:00
-- url     : https://prove2.me/theorems/f6bec6da-7e4f-42db-8467-371c15866974
-- title:
--   Two-parameter Watson specialization
-- statement:
--   For all complex a, b, q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k); ch04ScaledPoch(b,x,r,n)=∏_{k=0}^{n-1}(b-xr^k). Let L_n=ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n and R_n=ch04ScaledPoch b (a * q) q n * qPoch (-a * q) q n * (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) * qPochInf (-b * q ^ (n + 1)) q / qPoch q q n. The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum qPochInf (-a * q) q·∑L_n. Differs from the printed source: Our statement clears (-bq;q)_∞ into shifted tails and replaces (aq/b;q)_n b^n by ∏_{k<n}(b-aq^{k+1}), retaining b=0 and every complex a,b.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our statement clears (-bq;q)_∞ into shifted tails and replaces (aq/b;q)_n b^n by ∏_{k<n}(b-aq^{k+1}), retaining b=0 and every complex a,b.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.4, p. 84.

import Mathlib
import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_4 (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) ∧
    HasSum (fun n : ℕ =>
      ch04ScaledPoch b (a * q) q n * qPoch (-a * q) q n * (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) * qPochInf (-b * q ^ (n + 1)) q / qPoch q q n)
      ((qPochInf (-a * q) q) * (∑' n : ℕ,
        ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n)) := by sorry
end RamanujanLostNotebook.PartII
