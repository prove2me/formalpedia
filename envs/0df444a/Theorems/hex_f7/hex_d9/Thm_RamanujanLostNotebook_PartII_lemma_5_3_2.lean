-- Prove2me | Theorems.hex_f7.hex_d9.Thm_RamanujanLostNotebook_PartII_lemma_5_3_2
-- name    : RamanujanLostNotebook.PartII.lemma_5_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:51:16.148263+00:00
-- url     : https://prove2.me/theorems/f7d9c3ed-ea10-419f-9f81-7570174c8f61
-- title:
--   A q-Gauss limiting sum
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1 and |a|<1, ∑_{n≥0}a^n q^(n(n−1))/((a;q)_n(q;q)_n) converges absolutely to 1/(a;q)_∞.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Lemma 5.3.2, p. 100.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem lemma_5_3_2 (q a : ℂ) (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    HasSum (fun n : ℕ => a ^ n * q ^ (n * (n - 1)) / (qPoch a q n * qPoch q q n))
      (1 / qPochInf a q) := by sorry
end RamanujanLostNotebook.PartII
