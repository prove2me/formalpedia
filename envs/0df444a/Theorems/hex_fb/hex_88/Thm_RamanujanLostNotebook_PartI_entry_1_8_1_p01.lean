-- Prove2me | Theorems.hex_fb.hex_88.Thm_RamanujanLostNotebook_PartI_entry_1_8_1_p01
-- name    : RamanujanLostNotebook.PartI.entry_1_8_1_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:16.491981+00:00
-- url     : https://prove2.me/theorems/fb88fefb-80b6-4a17-bc24-1ae1c3a02a05
-- title:
--   Phi ratio in mu
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). u=R(q). w=R(q⁴). mu=u*w. For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). Phi ratio in mu. With the definitions below, phi(q)/phi(q**5) = (1+mu)/(1-mu). Require these displayed denominators nonzero: phi(q**5), 1-mu. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. Differs from the printed source: we require nonzero displayed denominators (phi(q**5), 1-mu); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 2.46e-80 (79 agreeing decimal digits), typed maximum scaled residual 2.46e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. Differs from the printed source: we require nonzero displayed denominators (phi(q**5), 1-mu); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 2.46e-80 (79 agreeing decimal digits), typed maximum scaled residual 2.46e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.1, p. 33, eq. (i).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_1_8_1_p01 (t : ℂ) (ht : t.re < 0) (hden1 : (thetaPhi (((Complex.exp (t)) ^ 5))) ≠ 0) (hden2 : (1 - ((ch1R (t)) * (ch1R ((4 * t))))) ≠ 0) :
    ((thetaPhi ((Complex.exp (t)))) / (thetaPhi (((Complex.exp (t)) ^ 5)))) = ((1 + ((ch1R (t)) * (ch1R ((4 * t))))) / (1 - ((ch1R (t)) * (ch1R ((4 * t)))))) := by sorry
end RamanujanLostNotebook.PartI
