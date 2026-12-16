-- Prove2me | Theorems.hex_f9.hex_e0.Thm_RamanujanLostNotebook_PartII_entry_6_5_3
-- name    : RamanujanLostNotebook.PartII.entry_6_5_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:27:43.407018+00:00
-- url     : https://prove2.me/theorems/f9e0090e-823a-40ba-aea3-6e0f6541b44d
-- title:
--   Euler variation with a free parameter
-- statement:
--   Write (x;r)_k=∏_{j=0}^{k−1}(1−x r^j), (x;r)_∞=∏_{j≥0}(1−x r^j). All parameters are complex and |q|<1. s sums n≥0, bt sums all integers, fs(f,M) sums 0≤n<M; qp and ip denote these finite and infinite symbols. th(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j−1)/2}; psi(q)=∑_{n≥0}q^{n(n+1)/2}, phi(q)=∑_{j∈ℤ}q^{j²}, ef(q)=(q;q)_∞, pt(a,q)=∑_{n≥0}a^nq^{n(n+1)/2}, omega=exp(2πi/3). In the displayed executable notation, lambda n: E means n↦E, ** means exponentiation, and // means exact integer division; //2 is exact at all specified indices. The Lean names qPoch, qPochInf, ramanujanTheta, thetaPhi, thetaPsi, eulerF, ch06PartialTheta, and ch06WarnaarKernel correspond to qp, ip, th, phi, psi, ef, pt, and wk respectively. Additional hypotheses, in explicit mathematical syntax: ∀ k : ℕ, qPoch (-q) q k ≠ 0; ∀ k : ℕ, qPoch (a * q) (q ^ 2) k ≠ 0; (qPochInf (a * q) (q ^ 2)) ≠ 0. The identity is s(lambda n: q**n/(qp(-q,q,n)*qp(a*q,q**2,n))) = 2*s(lambda n: a**n*q**(2*n*n)/qp(a*q,q**2,n))-ip(q,q**2)/ip(a*q,q**2)*s(lambda n: (-1)**n*qp(q,q**2,n)*a**n*q**(n*n)). All infinite families in this expression are summable or multipliable, as asserted in the conclusion. Differs from the printed source: We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The independent pre-compile audit confirms the regular-locus interpretation; maximum scaled residual <1e-99 (numerical evidence, not a proof).
--
--   **Discrepancy from the printed source.** We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The independent pre-compile audit confirms the regular-locus interpretation; maximum scaled residual <1e-99 (numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.5.3, p. 140.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_6_5_3 (q a : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (-q) q k ≠ 0)
    (hden2 : ∀ k : ℕ, qPoch (a * q) (q ^ 2) k ≠ 0)
    (hden3 : (qPochInf (a * q) (q ^ 2)) ≠ 0) :
    (Summable (fun n : ℕ => ((q ^ n) / ((qPoch (-q) q n) * (qPoch (a * q) (q ^ 2) n))))) ∧
    (Summable (fun n : ℕ => (((a ^ n) * (q ^ ((2 * n) * n))) / (qPoch (a * q) (q ^ 2) n)))) ∧
    (Summable (fun n : ℕ => (((((-1) ^ n) * (qPoch q (q ^ 2) n)) * (a ^ n)) * (q ^ (n * n))))) ∧
    (Multipliable (fun k : ℕ => 1 - q * (q ^ 2) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (a * q) * (q ^ 2) ^ k)) ∧
    ((∑' n : ℕ, ((q ^ n) / ((qPoch (-q) q n) * (qPoch (a * q) (q ^ 2) n)))) = ((2 * (∑' n : ℕ, (((a ^ n) * (q ^ ((2 * n) * n))) / (qPoch (a * q) (q ^ 2) n)))) - (((qPochInf q (q ^ 2)) / (qPochInf (a * q) (q ^ 2))) * (∑' n : ℕ, (((((-1) ^ n) * (qPoch q (q ^ 2) n)) * (a ^ n)) * (q ^ (n * n))))))) := by sorry
end RamanujanLostNotebook.PartII
