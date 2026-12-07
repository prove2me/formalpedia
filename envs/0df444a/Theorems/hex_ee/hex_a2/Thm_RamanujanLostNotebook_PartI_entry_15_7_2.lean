-- Prove2me | Theorems.hex_ee.hex_a2.Thm_RamanujanLostNotebook_PartI_entry_15_7_2
-- name    : RamanujanLostNotebook.PartI.entry_15_7_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:22:10.686773+00:00
-- url     : https://prove2.me/theorems/eea276f0-f52a-4258-a78a-8a1c61b2f374
-- title:
--   Alternative order-fifteen parameter
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. v(q) in (15.7.30), p.356; W distinguishes it from (15.7.1). The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. E(m;a,b)=∫_a^b(1-m sin²φ)^{-1/2}dφ, oriented interval integral. The parameter m is the squared modulus, not the modulus. For m<1 the denominator is strictly positive for every real φ and finite intervals are integrable. For 0<q<1, ∫₀^q F(t)F(t³)F(t⁵)F(t¹⁵)dt=E(9/25;2 arctan((1−3w)/(√5(1+3w))),2 arctan(1/√5))/5, where w=W₁₅(q). Differs from the printed source: The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The v of (15.7.30) is distinct from (15.7.1) and is named W here. The principal arctangent endpoint may be negative, retaining the integral orientation. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.05e-81. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The v of (15.7.30) is distinct from (15.7.1) and is named W here. The principal arctangent endpoint may be negative, retaining the integral orientation. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.05e-81. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.7.2, p. 356, eq. (15.7.31).

import Mathlib
import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_8b.hex_f7.Def_RamanujanLostNotebook_PartI_ch15_ch15W15
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_7_2 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) volume 0 q ∧
    1 * (∫ t in 0..q, ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) = (1 / 5 : ℝ) * ch15Elliptic (9 / 25 : ℝ)
      (2 * Real.arctan ((1 - 3 * ch15W15 q) / (Real.sqrt 5 * (1 + 3 * ch15W15 q))))
      (2 * Real.arctan (1 / Real.sqrt 5)) := by sorry
end RamanujanLostNotebook.PartI
