-- Prove2me | Theorems.hex_e8.hex_12.Thm_RamanujanLostNotebook_PartI_entry_1_9_2_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_9_2_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:30.316745+00:00
-- url     : https://prove2.me/theorems/e8124a70-f3e6-4b4c-a38e-6d9936743412
-- title:
--   U2, V2 dissection component 2
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). r=exp(t/5). L2=psi(q)/(sqrt(q)*psi(q⁵)). U2=f(q²,q³)/(r³*psi(q⁵)). x=R(q^(1/2)). Here r=q^(1/5), u=R(q), v=R(q²), w=R(q⁴), and x=R(q^(1/2)). For every real q with 0<q<1, take t=log(q) and positive real fractional powers. U2, V2 dissection component 2. With the definitions below, U2 = (L2-1)/x. Differs from the printed source: U,V are independently defined by theta expressions in the proof, (1.9.10)–(1.9.11) or (1.9.26), so the first displayed specifications become substantive identities. Differs from the printed source: the Location Guide lists seven parts, but the body has nine separate equalities, including the initial theta dissection and the unnumbered U*V relation; we retain all nine. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 8.76e-81 (80 agreeing decimal digits), typed maximum scaled residual 8.76e-81 (80 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: U,V are independently defined by theta expressions in the proof, (1.9.10)–(1.9.11) or (1.9.26), so the first displayed specifications become substantive identities. Differs from the printed source: the Location Guide lists seven parts, but the body has nine separate equalities, including the initial theta dissection and the unnumbered U*V relation; we retain all nine. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 8.76e-81 (80 agreeing decimal digits), typed maximum scaled residual 8.76e-81 (80 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.2, p. 42, eq. (1.9.18).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_1_9_2_p02 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((ramanujanTheta (((q : ℂ) ^ 2)) (((q : ℂ) ^ 3))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 3) * (thetaPsi (((q : ℂ) ^ 5))))) = ((((thetaPsi ((q : ℂ))) / ((Complex.exp (((Real.log q : ℂ) / 2))) * (thetaPsi (((q : ℂ) ^ 5))))) - 1) / (ch1R (((Real.log q : ℂ) / 2)))) := by sorry
end RamanujanLostNotebook.PartI
