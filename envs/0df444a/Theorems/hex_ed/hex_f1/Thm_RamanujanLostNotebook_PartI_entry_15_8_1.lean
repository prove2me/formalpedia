-- Prove2me | Theorems.hex_ed.hex_f1.Thm_RamanujanLostNotebook_PartI_entry_15_8_1
-- name    : RamanujanLostNotebook.PartI.entry_15_8_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:22:11.639635+00:00
-- url     : https://prove2.me/theorems/edf19fe8-2d64-4af9-b608-936852039aa5
-- title:
--   Order-fourteen incomplete elliptic integral
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. v(q) of (15.8.1), p.356. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. E(m;a,b)=∫_a^b(1-m sin²φ)^{-1/2}dφ, oriented interval integral. The parameter m is the squared modulus, not the modulus. For m<1 the denominator is strictly positive for every real φ and finite intervals are integrable. For 0<q<e^{-2π/√14}, set c=√(13+16√2)/7, m=(16√2−13)/(32√2), v=v₁₄(q). Then ∫₀^q F(t)F(t²)F(t⁷)F(t¹⁴)dt=E(m;arccos(c(1+v)/(1−v)),arccos c)/√(8√2). Differs from the printed source: The source does not specify the real increasing branch. We require 0<q<exp(-2π/√14); v turns there. At q=0.55, the unrestricted positive-real-root / principal-angle integral expressions are defined real quantities but unequal: left side 0.32132051667445243760366767151485959020417256452901, right side 0.0089031426700281014245942746079752873362797762528796 (item 1, closed by the coordinator on 2026-10-09). This branch restriction is ours; numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The source does not specify the real increasing branch. We require 0<q<exp(-2π/√14); v turns there. At q=0.55, the unrestricted positive-real-root / principal-angle integral expressions are defined real quantities but unequal: left side 0.32132051667445243760366767151485959020417256452901, right side 0.0089031426700281014245942746079752873362797762528796 (item 1, closed by the coordinator on 2026-10-09). This branch restriction is ours; numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.8.1, p. 359, eq. (15.8.14); display p.360.

import Mathlib
import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_c7.hex_16.Def_RamanujanLostNotebook_PartI_ch15_ch15V14
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_8_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 14)) :
    IntervalIntegrable (fun t : ℝ => ch15F t * ch15F (t ^ 2) * ch15F (t ^ 7) * ch15F (t ^ 14)) volume 0 q ∧
    1 * (∫ t in 0..q, ch15F t * ch15F (t ^ 2) * ch15F (t ^ 7) * ch15F (t ^ 14)) = 1 / Real.sqrt (8 * Real.sqrt 2) *
      ch15Elliptic ((16 * Real.sqrt 2 - 13) / (32 * Real.sqrt 2))
        (Real.arccos ((Real.sqrt (13 + 16 * Real.sqrt 2) / 7) * (1 + ch15V14 q) / (1 - ch15V14 q)))
        (Real.arccos (Real.sqrt (13 + 16 * Real.sqrt 2) / 7)) := by sorry
end RamanujanLostNotebook.PartI
