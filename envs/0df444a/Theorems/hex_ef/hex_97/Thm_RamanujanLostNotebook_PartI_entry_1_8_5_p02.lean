-- Prove2me | Theorems.hex_ef.hex_97.Thm_RamanujanLostNotebook_PartI_entry_1_8_5_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_8_5_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:17.629111+00:00
-- url     : https://prove2.me/theorems/ef97cab9-f0bc-4607-aa6a-16c5d41ee503
-- title:
--   Discriminant quotient in k 2
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). u=R(q). v=R(q²). k=u*v². For every real q with 0<q<1, take t=log(q) and positive real fractional powers, with k=R(q)R(q²)²≤sqrt(5)-2. Discriminant quotient in k 2. With the definitions below, (k/(1-k**2))**5*(1+k-k**2)/(1-4*k-k**2) = q**5*poch(-(q**5),q**5)**24. Require these displayed denominators nonzero: 1-k**2, 1-4*k-k**2. Differs from the printed source: the k≤sqrt(5)-2 condition of Entry 1.8.2 is explicit here as well, specifying the real-radical locus used by the surrounding argument. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. Differs from the printed source: we require nonzero displayed denominators (1-k**2, 1-4*k-k**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 4.53e-79 (78 agreeing decimal digits), typed maximum scaled residual 4.53e-79 (78 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the k≤sqrt(5)-2 condition of Entry 1.8.2 is explicit here as well, specifying the real-radical locus used by the surrounding argument. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. Differs from the printed source: we require nonzero displayed denominators (1-k**2, 1-4*k-k**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 4.53e-79 (78 agreeing decimal digits), typed maximum scaled residual 4.53e-79 (78 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.5, p. 37, eq. (ii).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_1_8_5_p02 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hk : ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)).re ≤ Real.sqrt 5 - 2) (hden1 : (1 - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)) ≠ 0) (hden2 : ((1 - (4 * ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)))) - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)) ≠ 0) :
    ((((((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) / (1 - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2))) ^ 5) * ((1 + ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))) - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2))) / ((1 - (4 * ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)))) - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2))) = (((q : ℂ) ^ 5) * ((qPochInf ((-((q : ℂ) ^ 5))) (((q : ℂ) ^ 5))) ^ 24)) := by sorry
end RamanujanLostNotebook.PartI
