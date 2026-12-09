-- Prove2me | Theorems.hex_f8.hex_11.Thm_RamanujanLostNotebook_PartI_entry_2_5_1_d_complex
-- name    : RamanujanLostNotebook.PartI.entry_2_5_1_d_complex
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:37:25.402354+00:00
-- url     : https://prove2.me/theorems/f8112ccf-efae-4f64-bef3-9fa53ff19417
-- title:
--   Complex quartic for the first theta ratio
-- statement:
--   For every complex z with Re(z)<0 let q=exp(z) and r=exp(z/5). (a;q)_j is the finite product of 1-a*q^k for 0<=k<j; chi(q)=prod_{k>=0}(1+q^(2*k+1)); phi(q)=sum_{j in Z}q^(j^2); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j and H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; R(q;r)=r*H(q)/G(q). t1(z)=exp(z/6)*chi(-q)/chi(-q^5), s1(z)=phi(-q)/phi(-q^5); t2(z)=r*chi(-r)/chi(-q^5), s2(z)=phi(-r)/phi(-q^5). All products and sums have arguments in the open unit disk. Assertion, including nonvanishing conclusions: thetaChi (-Complex.exp (5 * z)) ≠ 0 ∧
--    thetaPhi (-Complex.exp (5 * z)) ≠ 0 ∧
--    (
--    let t := ch02T1 z
--    let s := ch02S1 z
--    s ^ 4 - (1 + t ^ 6) * s ^ 2 + 5 * t ^ 6 = 0
--    ). Differs from the printed source: the radical formula of Entry 2.5.1(iv), p.76, is accompanied by its branch-free quartic derived on p.77. Compatible powers use q=exp(z) on Re(z)<0. The corrected real formula remains a separate record and its branch selection requires proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the radical formula of Entry 2.5.1(iv), p.76, is accompanied by its branch-free quartic derived on p.77. Compatible powers use q=exp(z) on Re(z)<0. The corrected real formula remains a separate record and its branch selection requires proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.5.1, p. 77, quartic in the proof of Entry 2.5.1(iv), p.77.

import Mathlib
import Definitions.hex_a2.hex_e0.Def_RamanujanLostNotebook_PartI_ch02_ch02S1
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_2_5_1_d_complex (z : ℂ) (hz : z.re < 0) :
    thetaChi (-Complex.exp (5 * z)) ≠ 0 ∧
    thetaPhi (-Complex.exp (5 * z)) ≠ 0 ∧
    (
  let t := ch02T1 z
  let s := ch02S1 z
  s ^ 4 - (1 + t ^ 6) * s ^ 2 + 5 * t ^ 6 = 0
    ) := by sorry
end RamanujanLostNotebook.PartI
