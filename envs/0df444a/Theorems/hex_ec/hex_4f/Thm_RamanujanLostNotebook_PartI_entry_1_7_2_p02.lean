-- Prove2me | Theorems.hex_ec.hex_4f.Thm_RamanujanLostNotebook_PartI_entry_1_7_2_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_7_2_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:16.270102+00:00
-- url     : https://prove2.me/theorems/ec4f5b08-7338-43b5-9054-39ae665483d3
-- title:
--   Golden-ratio product refinement 2
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). quad(z,c,step,start)=product over j≥0 of (1+c*z^(start+step*j)+z^(2*(start+step*j))). alpha=(1-sqrt(5))/2. beta=(1+sqrt(5))/2. s5=sqrt(5). For every complex q with |q|<1. Golden-ratio product refinement 2. With the definitions below, phi(q)-s5*phi(q**5) = (1-s5)*e(q**2)/(quad(q,-alpha,2,2)*quad(q,beta,2,1)). The displayed infinite quadratic products, and reciprocal products where used, converge. Differs from the printed source: the book says a manuscript misprint was corrected before presenting Entry 1.7.2 (p.29), without identifying the original glyph here. We state the editors’ displayed formulas, not an independently inspected manuscript. The independent pre-compile audit confirms the book's displayed editorial formula and typed form agree: printed maximum scaled residual 2.07e-80 (79 agreeing decimal digits), typed maximum scaled residual 2.07e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the book says a manuscript misprint was corrected before presenting Entry 1.7.2 (p.29), without identifying the original glyph here. We state the editors’ displayed formulas, not an independently inspected manuscript. The independent pre-compile audit confirms the book's displayed editorial formula and typed form agree: printed maximum scaled residual 2.07e-80 (79 agreeing decimal digits), typed maximum scaled residual 2.07e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.7.2, p. 30, eq. (ii).

import Mathlib
import Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_1_7_2_p02 (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => (1 + (-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (2 + 2 * n) + q ^ (2 * (2 + 2 * n)))) ∧
    (Multipliable (fun n : ℕ => (1 + (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) ∧
    (((thetaPhi (q)) - (((Real.sqrt 5 : ℝ) : ℂ) * (thetaPhi ((q ^ 5))))) = (((1 - ((Real.sqrt 5 : ℝ) : ℂ)) * (eulerF ((q ^ 2)))) / ((ch1QuadraticProduct (q) ((-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))) (2) (2)) * (ch1QuadraticProduct (q) ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) (2) (1)))))) := by sorry
end RamanujanLostNotebook.PartI
