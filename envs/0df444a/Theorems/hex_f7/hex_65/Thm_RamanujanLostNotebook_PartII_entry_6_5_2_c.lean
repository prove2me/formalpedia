-- Prove2me | Theorems.hex_f7.hex_65.Thm_RamanujanLostNotebook_PartII_entry_6_5_2_c
-- name    : RamanujanLostNotebook.PartII.entry_6_5_2_c
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:26:44.640997+00:00
-- url     : https://prove2.me/theorems/f7659ea8-c221-4c4f-8449-ef9c6be250d9
-- title:
--   Odd-length bilateral quotient
-- statement:
--   Write (x;r)_k=∏_{j=0}^{k−1}(1−x r^j), (x;r)_∞=∏_{j≥0}(1−x r^j). All parameters are complex and |q|<1. s sums n≥0, bt sums all integers, fs(f,M) sums 0≤n<M; qp and ip denote these finite and infinite symbols. th(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j−1)/2}; psi(q)=∑_{n≥0}q^{n(n+1)/2}, phi(q)=∑_{j∈ℤ}q^{j²}, ef(q)=(q;q)_∞, pt(a,q)=∑_{n≥0}a^nq^{n(n+1)/2}, omega=exp(2πi/3). In the displayed executable notation, lambda n: E means n↦E, ** means exponentiation, and // means exact integer division; //2 is exact at all specified indices. The Lean names qPoch, qPochInf, ramanujanTheta, thetaPhi, thetaPsi, eulerF, ch06PartialTheta, and ch06WarnaarKernel correspond to qp, ip, th, phi, psi, ef, pt, and wk respectively. Additional hypotheses, in explicit mathematical syntax: ∀ k : ℕ, qPoch q q k ≠ 0; (thetaPhi (-q)) ≠ 0. The identity is s(lambda n: q**n/qp(q,q,2*n+1)) = (bt(lambda n: q**(12*n*n+5*n))-q**2*bt(lambda n: q**(12*n*n+11*n)))/phi(-q). All infinite families in this expression are summable or multipliable, as asserted in the conclusion. Differs from the printed source: We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The independent pre-compile audit confirms the regular-locus interpretation; maximum scaled residual <1e-99 (numerical evidence, not a proof).
--
--   **Discrepancy from the printed source.** We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The independent pre-compile audit confirms the regular-locus interpretation; maximum scaled residual <1e-99 (numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.5.2, p. 137, eq. (6.5.9).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_6_5_2_c (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch q q k ≠ 0)
    (hden2 : (thetaPhi (-q)) ≠ 0) :
    (Summable (fun n : ℕ => ((q ^ n) / (qPoch q q ((2 * n) + 1))))) ∧
    (Summable (fun n : ℤ => (q ^ ((((12 * n) * n) + (5 * n))).toNat))) ∧
    (Summable (fun n : ℤ => (q ^ ((((12 * n) * n) + (11 * n))).toNat))) ∧
    (Summable (fun k : ℤ => (-q) ^ (k.natAbs ^ 2))) ∧
    ((∑' n : ℕ, ((q ^ n) / (qPoch q q ((2 * n) + 1)))) = (((∑' n : ℤ, (q ^ ((((12 * n) * n) + (5 * n))).toNat)) - ((q ^ 2) * (∑' n : ℤ, (q ^ ((((12 * n) * n) + (11 * n))).toNat)))) / (thetaPhi (-q)))) := by sorry
end RamanujanLostNotebook.PartII
