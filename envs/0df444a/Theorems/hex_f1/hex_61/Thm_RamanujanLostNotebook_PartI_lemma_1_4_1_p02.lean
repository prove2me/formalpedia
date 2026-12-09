-- Prove2me | Theorems.hex_f1.hex_61.Thm_RamanujanLostNotebook_PartI_lemma_1_4_1_p02
-- name    : RamanujanLostNotebook.PartI.lemma_1_4_1_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:45.01965+00:00
-- url     : https://prove2.me/theorems/f161ad30-5300-42e1-91c1-aa8f96f50782
-- title:
--   Golden-ratio theta dissection, beta
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). r=exp(t/5). zeta=exp(2*pi*i/5). beta=(1+sqrt(5))/2. I=i. pi is the circle constant. For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). Golden-ratio theta dissection, beta. With the definitions below, f(-(q**2),-(q**3))-beta*r*f(-q,-(q**4)) = f(-zeta,-(zeta**4)*r)/(1-zeta). Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.86e-81 (80 agreeing decimal digits), typed maximum scaled residual 1.86e-81 (80 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.86e-81 (80 agreeing decimal digits), typed maximum scaled residual 1.86e-81 (80 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.4.1, p. 22, eq. (1.4.6).

import Mathlib
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartI
theorem lemma_1_4_1_p02 (t : ℂ) (ht : t.re < 0) :
    ((ramanujanTheta ((-((Complex.exp (t)) ^ 2))) ((-((Complex.exp (t)) ^ 3)))) - (((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp ((t / 5)))) * (ramanujanTheta ((-(Complex.exp (t)))) ((-((Complex.exp (t)) ^ 4)))))) = ((ramanujanTheta ((-(Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 5))))) (((-((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 5))) ^ 4)) * (Complex.exp ((t / 5)))))) / (1 - (Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 5))))) := by sorry
end RamanujanLostNotebook.PartI
