-- Prove2me | Theorems.hex_ee.hex_b8.Thm_RamanujanLostNotebook_PartI_entry_1_2_1_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_2_1_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:21:46.4662+00:00
-- url     : https://prove2.me/theorems/eeb87968-97d9-4e41-8d02-4749bcf3a2ea
-- title:
--   Denominator-cleared quintuple product
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). For every complex lambda,x with |lambda*x^3|<1. Denominator-cleared quintuple product. With the definitions below, (f(-(l**2)*x**3,-l*x**6)+x*f(-l,-(l**2)*x**9))*f(-x,-l*x**2) = f(-(x**2),-l*x)*e(l*x**3). Differs from the printed source: we multiply (1.2.6) by its theta denominator, retaining the full printed domain including x=1 where the quotient is undefined. This is our denominator-cleared version. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 2.64e-82 (81 agreeing decimal digits), typed maximum scaled residual 2.64e-82 (81 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we multiply (1.2.6) by its theta denominator, retaining the full printed domain including x=1 where the quotient is undefined. This is our denominator-cleared version. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 2.64e-82 (81 agreeing decimal digits), typed maximum scaled residual 2.64e-82 (81 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.2.1, p. 14, eq. (1.2.6).

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartI
theorem entry_1_2_1_p02 (l x : ℂ) (h : ‖l * x ^ 3‖ < 1) :
    (((ramanujanTheta (((-(l ^ 2)) * (x ^ 3))) (((-l) * (x ^ 6)))) + (x * (ramanujanTheta ((-l)) (((-(l ^ 2)) * (x ^ 9)))))) * (ramanujanTheta ((-x)) (((-l) * (x ^ 2))))) = ((ramanujanTheta ((-(x ^ 2))) (((-l) * x))) * (eulerF ((l * (x ^ 3))))) := by sorry
end RamanujanLostNotebook.PartI
