-- Prove2me | Theorems.hex_f2.hex_6c.Thm_RamanujanLostNotebook_PartII_entry_5_4_1
-- name    : RamanujanLostNotebook.PartII.entry_5_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:50:43.348421+00:00
-- url     : https://prove2.me/theorems/f26c773e-d44f-4f37-92a1-92f87c71fbad
-- title:
--   Branch-independent partial theta identity
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1 and a≠0,−1, ∑_{n≥0}(−1)^n(−aq;q)_n(−q/a;q)_n q^(n(n+1)/2)/(q^(n+1);q)_(n+1) converges absolutely to (1/(1+a))∑_{n≥0}(−1)^n(a^(n+1)+a^(−n))q^(n(n+1)); the latter row is also absolutely summable. Differs from the printed source: the half-powers in Entry 5.4.1 (p.107) are eliminated by the branch-independent identity (a^(n+1/2)+a^(−n−1/2))/(a^(1/2)+a^(−1/2))=(a^(n+1)+a^(−n))/(a+1). This is the integer-power form already derived in the printed proof (5.4.1); the printed exclusions a≠0,−1 are kept. Independent pre-compile audit found residuals ≤2.2e−61 for both printed square-root branches and ≤1.6e−61 for the integer-power form; expansion gives the same ratio (a^(n+1)+a^(−n))/(a+1). This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the half-powers in Entry 5.4.1 (p.107) are eliminated by the branch-independent identity (a^(n+1/2)+a^(−n−1/2))/(a^(1/2)+a^(−1/2))=(a^(n+1)+a^(−n))/(a+1). This is the integer-power form already derived in the printed proof (5.4.1); the printed exclusions a≠0,−1 are kept. Independent pre-compile audit found residuals ≤2.2e−61 for both printed square-root branches and ≤1.6e−61 for the integer-power form; expansion gives the same ratio (a^(n+1)+a^(−n))/(a+1). This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.4.1, p. 107, eq. (5.4.1).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_5_4_1 (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (ha1 : a ≠ -1) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * qPoch (-a * q) q n * qPoch (-q / a) q n /
        qPoch (q ^ (n + 1)) q (n + 1) * q ^ (n * (n + 1) / 2))
      ((∑' n : ℕ, (-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) *
        q ^ (n * (n + 1))) / (1 + a)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) * q ^ (n * (n + 1))) := by sorry
end RamanujanLostNotebook.PartII
