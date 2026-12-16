-- Prove2me | Theorems.hex_fa.hex_49.Thm_RamanujanLostNotebook_PartII_entry_3_3_2
-- name    : RamanujanLostNotebook.PartII.entry_3_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:35.106284+00:00
-- url     : https://prove2.me/theorems/fa492227-05e5-440e-9487-a7780e345af3
-- title:
--   Lambert tails for a four-product quotient
-- statement:
--   For complex a,b,u with |a|<1, |b|<1 and u≠0, set k=ab. Require u+k^j≠0 and 1+u k^j≠0 for every integer j≥1 and (a;k)_∞(b;k)_∞(−uk;k)_∞(−k/u;k)_∞≠0, all the displayed series converge absolutely and
--   $\frac{(((\frac{(-a)}{u};(a\,b))_{\infty}\,(((-b)\,u);(a\,b))_{\infty})\,{((a\,b);(a\,b))_{\infty}}^{2})}{((((a;(a\,b))_{\infty}\,(b;(a\,b))_{\infty})\,(((-u)\,(a\,b));(a\,b))_{\infty})\,(\frac{(-(a\,b))}{u};(a\,b))_{\infty})}=(1+((u+1)\,\sum_{n\ge0}(\frac{{a}^{n+1}}{(u+{(a\,b)}^{n+1})}+\frac{{b}^{n+1}}{(1+(u\,{(a\,b)}^{n+1}))})))$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used. Differs from the printed source: |ab|<1 is replaced by |a|<1 and |b|<1, and u≠0 and all displayed denominator exclusions are explicit (ours). At a=2,b=0,u=1 the printed right summands grow as 2^j. The corrected bidisk is required for convergence; zero a or b remains allowed. The independent pre-compile audit confirms the false printed product-only convergence domain and the corrected bidisk: maximum residual 5.239546e-58 and minimum agreement 57.987 digits on the common regular locus. These finite-cutoff numerical comparisons are evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: |ab|<1 is replaced by |a|<1 and |b|<1, and u≠0 and all displayed denominator exclusions are explicit (ours). At a=2,b=0,u=1 the printed right summands grow as 2^j. The corrected bidisk is required for convergence; zero a or b remains allowed. The independent pre-compile audit confirms the false printed product-only convergence domain and the corrected bidisk: maximum residual 5.239546e-58 and minimum agreement 57.987 digits on the common regular locus. These finite-cutoff numerical comparisons are evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.3.2, p. 57, eq. (3.3.3).

import Mathlib
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_3_2 (a b u : ℂ)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : u ≠ 0)
    (hfin : ∀ n : ℕ, u + (a * b) ^ (n + 1) ≠ 0 ∧ 1 + u * (a * b) ^ (n + 1) ≠ 0)
    (hinf : qPochInf a (a * b) * qPochInf b (a * b) * qPochInf (-u * (a * b)) (a * b) * qPochInf (-(a * b) / u) (a * b) ≠ 0) :
    Summable (fun n : ℕ => (((a ^ (n+1)) / (u + ((a * b) ^ (n+1)))) + ((b ^ (n+1)) / ((1 : ℂ) + (u * ((a * b) ^ (n+1))))))) ∧
    ((((qPochInf ((-a) / u) (a * b)) * (qPochInf ((-b) * u) (a * b))) * ((qPochInf (a * b) (a * b)) ^ (2))) / ((((qPochInf a (a * b)) * (qPochInf b (a * b))) * (qPochInf ((-u) * (a * b)) (a * b))) * (qPochInf ((-(a * b)) / u) (a * b)))) =
      ((1 : ℂ) + ((u + (1 : ℂ)) * (∑' n : ℕ, (((a ^ (n+1)) / (u + ((a * b) ^ (n+1)))) + ((b ^ (n+1)) / ((1 : ℂ) + (u * ((a * b) ^ (n+1))))))))) := by sorry
end RamanujanLostNotebook.PartII
