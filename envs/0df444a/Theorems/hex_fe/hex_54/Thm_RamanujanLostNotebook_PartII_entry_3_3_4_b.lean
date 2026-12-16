-- Prove2me | Theorems.hex_fe.hex_54.Thm_RamanujanLostNotebook_PartII_entry_3_3_4_b
-- name    : RamanujanLostNotebook.PartII.entry_3_3_4_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:27.896984+00:00
-- url     : https://prove2.me/theorems/fe54f831-ed5c-4189-8eb1-3683ca1ce9d1
-- title:
--   Cubic theta quotient as accelerated Lambert difference
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $(\sum_{n\ge0}(\frac{(1+{q}^{3*n+1})}{(1-{q}^{3*n+1})}\,{q}^{3*n^2+2*n})-\sum_{n\ge0}(\frac{(1+{q}^{3*n+2})}{(1-{q}^{3*n+2})}\,{q}^{3*n^2+4*n+1}))=\frac{{({q}^{3};{q}^{3})_{\infty}}^{3}}{(q;q)_{\infty}}$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.3.4, p. 57, eq. (3.3.8).

import Mathlib
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_3_4_b (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((1 : ℂ) + (q ^ (3*n+1))) / ((1 : ℂ) - (q ^ (3*n+1)))) * (q ^ (3*n^2+2*n)))) ∧
    Summable (fun n : ℕ => ((((1 : ℂ) + (q ^ (3*n+2))) / ((1 : ℂ) - (q ^ (3*n+2)))) * (q ^ (3*n^2+4*n+1)))) ∧
    ((∑' n : ℕ, ((((1 : ℂ) + (q ^ (3*n+1))) / ((1 : ℂ) - (q ^ (3*n+1)))) * (q ^ (3*n^2+2*n)))) - (∑' n : ℕ, ((((1 : ℂ) + (q ^ (3*n+2))) / ((1 : ℂ) - (q ^ (3*n+2)))) * (q ^ (3*n^2+4*n+1))))) =
      (((qPochInf (q ^ (3)) (q ^ (3))) ^ (3)) / (qPochInf q q)) := by sorry
end RamanujanLostNotebook.PartII
