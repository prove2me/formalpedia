-- Prove2me | Theorems.hex_e4.hex_1f.Thm_RamanujanLostNotebook_PartI_equation_1_1_11_p01
-- name    : RamanujanLostNotebook.PartI.equation_1_1_11_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:25:24.453979+00:00
-- url     : https://prove2.me/theorems/e41f5d30-b4af-4d9a-973e-34c602fdebbd
-- title:
--   Fifth-power reciprocal Rogers–Ramanujan identity
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). u=R(q). For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). Fifth-power reciprocal Rogers–Ramanujan identity. With the definitions below, 1/u**5-11-u**5 = e(q)**6/(q*e(q**5)**6). Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.41e-78 (77 agreeing decimal digits), typed maximum scaled residual 1.41e-78 (77 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.41e-78 (77 agreeing decimal digits), typed maximum scaled residual 1.41e-78 (77 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Equation 1.1.11, p. 11, eq. (1.1.11).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem equation_1_1_11_p01 (t : ℂ) (ht : t.re < 0) :
    (((1 / ((ch1R (t)) ^ 5)) - 11) - ((ch1R (t)) ^ 5)) = (((eulerF ((Complex.exp (t)))) ^ 6) / ((Complex.exp (t)) * ((eulerF (((Complex.exp (t)) ^ 5))) ^ 6))) := by sorry
end RamanujanLostNotebook.PartI
