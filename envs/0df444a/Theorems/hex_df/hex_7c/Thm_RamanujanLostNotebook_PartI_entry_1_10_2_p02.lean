-- Prove2me | Theorems.hex_df.hex_7c.Thm_RamanujanLostNotebook_PartI_entry_1_10_2_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_10_2_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:21:56.501418+00:00
-- url     : https://prove2.me/theorems/df7cee4c-54fc-4ec6-b560-ad63558ca057
-- title:
--   Ferrari formula for R(q³)
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). sqrt and root 3 are principal complex roots (positive on positive real inputs); rpow of positive real quantities takes the positive real value. u=R(q). omega=exp(2*pi*i/3). I=i. pi is the circle constant. For every real q with 0<q<1, take t=log(q) and positive real fractional powers. Ferrari formula for R(q³). With the definitions below, 4*rr(3*t) = u**3-sqrt(u**6+u*(8+4*(e(q)**2/(exp(t/3)*e(q**5)**2))))+sqrt(u**6+u*(8+4*(e(q)**2/(exp(t/3)*e(q**5)**2))*omega))+sqrt(u**6+u*(8+4*(e(q)**2/(exp(t/3)*e(q**5)**2))*omega**2)). Differs from the printed source: we use the principal-root version the book prints; p.53 says the manuscript instead selected the other real quartic root with arguments in [pi,3*pi). This branch correction is the book’s authors’. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the book's displayed editorial formula and typed form agree: printed maximum scaled residual 2.07e-80 (79 agreeing decimal digits), typed maximum scaled residual 2.07e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we use the principal-root version the book prints; p.53 says the manuscript instead selected the other real quartic root with arguments in [pi,3*pi). This branch correction is the book’s authors’. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the book's displayed editorial formula and typed form agree: printed maximum scaled residual 2.07e-80 (79 agreeing decimal digits), typed maximum scaled residual 2.07e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.10.2, p. 45, eq. (1.10.8).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_1_10_2_p02 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (4 * (ch1R ((3 * (Real.log q : ℂ))))) = (((((ch1R ((Real.log q : ℂ))) ^ 3) - (ch1SquareRoot ((((ch1R ((Real.log q : ℂ))) ^ 6) + ((ch1R ((Real.log q : ℂ))) * (8 + (4 * (((eulerF ((q : ℂ))) ^ 2) / ((Complex.exp (((Real.log q : ℂ) / 3))) * ((eulerF (((q : ℂ) ^ 5))) ^ 2)))))))))) + (ch1SquareRoot ((((ch1R ((Real.log q : ℂ))) ^ 6) + ((ch1R ((Real.log q : ℂ))) * (8 + ((4 * (((eulerF ((q : ℂ))) ^ 2) / ((Complex.exp (((Real.log q : ℂ) / 3))) * ((eulerF (((q : ℂ) ^ 5))) ^ 2)))) * (Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3)))))))))) + (ch1SquareRoot ((((ch1R ((Real.log q : ℂ))) ^ 6) + ((ch1R ((Real.log q : ℂ))) * (8 + ((4 * (((eulerF ((q : ℂ))) ^ 2) / ((Complex.exp (((Real.log q : ℂ) / 3))) * ((eulerF (((q : ℂ) ^ 5))) ^ 2)))) * ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) ^ 2)))))))) := by sorry
end RamanujanLostNotebook.PartI
