-- Prove2me | Theorems.hex_ff.hex_44.Thm_RamanujanLostNotebook_PartI_entry_16_1_4
-- name    : RamanujanLostNotebook.PartI.entry_16_1_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:28:07.231651+00:00
-- url     : https://prove2.me/theorems/ff44c1ed-bb98-4b42-bdd4-20540d2da782
-- title:
--   Gaussian integral of two opposite growing products
-- statement:
--   Let a,b be complex, m,k real, k nonzero, |a|,|b|<1, |a| exp(-k^2+2mk)<1 and |b| exp(-k^2-2mk)<1. Put q=exp(-2k^2), with (z;q)_infinity=product over j>=0 of (1-z q^j) and (q;q)_n=product over j=1,...,n of (1-q^j). The function f(x)=exp(-x^2+2mx)(-a exp(-2k^2+2kx);q)_infinity(-b exp(-2k^2-2kx);q)_infinity is absolutely integrable. The product of (a exp(-k^2+2mk);q)_infinity and (b exp(-k^2-2mk);q)_infinity is nonzero, and its integral equals sqrt(pi) exp(m^2)(abq;q)_infinity divided by that product. Differs from the printed source: we exclude k=0, allowed by the printed real-k hypothesis, because q=exp(-2k^2)=1 is outside the analytic q-product domain. We also require |a| exp(-k^2+2mk)<1 and |b| exp(-k^2-2mk)<1, absent from the printed |a|,|b|<1. These are the two geometric parameters of the proof on p.370; a=exp(-1),b=1/4,m=k=1 makes the first printed right denominator zero. This domain repair is ours, not an editorial correction.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we exclude k=0, allowed by the printed real-k hypothesis, because q=exp(-2k^2)=1 is outside the analytic q-product domain. We also require |a| exp(-k^2+2mk)<1 and |b| exp(-k^2-2mk)<1, absent from the printed |a|,|b|<1. These are the two geometric parameters of the proof on p.370; a=exp(-1),b=1/4,m=k=1 makes the first printed right denominator zero. This domain repair is ours, not an editorial correction.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 16, Entry 16.1.4, p. 368, eq. (16.1.6).

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_16_1_4 (a b : ℂ) (m k : ℝ) (hk : k ≠ 0)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hgeom_a : ‖a‖ * Real.exp (-(k ^ 2) + 2 * m * k) < 1)
    (hgeom_b : ‖b‖ * Real.exp (-(k ^ 2) - 2 * m * k) < 1) :
    let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
    let f : ℝ → ℂ := fun x =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) * qPochInf (-a * (Real.exp (-2 * k ^ 2 + 2 * k * x) : ℂ)) q * qPochInf (-b * (Real.exp (-2 * k ^ 2 - 2 * k * x) : ℂ)) q
    Integrable f ∧ (qPochInf (a * (Real.exp (-(k ^ 2) + 2 * m * k) : ℂ)) q *
        qPochInf (b * (Real.exp (-(k ^ 2) - 2 * m * k) : ℂ)) q) ≠ 0 ∧
      (∫ x : ℝ, f x) =
        (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) * qPochInf (a * b * q) q / (qPochInf (a * (Real.exp (-(k ^ 2) + 2 * m * k) : ℂ)) q * qPochInf (b * (Real.exp (-(k ^ 2) - 2 * m * k) : ℂ)) q) := by sorry
end RamanujanLostNotebook.PartI
