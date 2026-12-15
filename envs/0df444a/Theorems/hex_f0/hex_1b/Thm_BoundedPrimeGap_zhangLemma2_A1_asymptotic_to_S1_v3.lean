-- Prove2me | Theorems.hex_f0.hex_1b.Thm_BoundedPrimeGap_zhangLemma2_A1_asymptotic_to_S1_v3
-- name    : BoundedPrimeGap.zhangLemma2_A1_asymptotic_to_S1_v3
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-15T03:38:03.80795+00:00
-- url     : https://prove2.me/theorems/f01bec0b-9599-56c8-bd78-4807e5eab4a8
-- title:
--   Zhang section 4 v3: from the A1(d) asymptotic to the S1 main term
-- statement:
--   Zhang (2014), section 4, equations (4.1)-(4.21).  Expanding the GPY
--   sieve square $S_1=\sum_{n\sim x}\lambda(n)^2$ gives a double sum over
--   $d_1,d_2\mid P$ with main term $x\cdot T_1$; inserting the Lemma 2
--   asymptotic for $A_1(d)$ and applying the Dirichlet-series evaluation
--   (3.5)/(Lemma 3) yields
--   $$
--   \log(3x)S_1=\frac{1168}{293}M+O(\kappa_1 M),\qquad \kappa_1<e^{-1200},
--   $$
--   with $M=Cx(\log x)^{k_0+2l_0+1}$.  The Lemma 2 asymptotic (O4) is an
--   explicit argument.  The genuinely Open analytic content is the section 4
--   binomial/dispersion rearrangement; the statement itself matches exactly the
--   existing `zhang_S1_deviation_estimate` goal.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
import Definitions.hex_be.hex_48.Def_ZhangLemma2Contour_v3
open Filter
open Topology
open Complex

namespace BoundedPrimeGap

theorem zhangLemma2_A1_asymptotic_to_S1_v3
    (hO4 : ∀ {k : ℕ} (h : Fin k → ℕ),
      ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, d ≠ 0 → (d : ℝ) < zhangD x →
        ‖zhangA1Sum h x d -
          (zhangTheta1Local h d 0 / (Nat.factorial zhangL0 : ℂ)) *
            (Real.log (zhangD x / (d : ℝ)) : ℂ) ^ zhangL0‖
        ≤ C * (Real.log (x : ℝ)) ^ zhangL0)
    {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
    ∃ C : ℝ, 0 < C ∧
    ∃ κ1 : ℝ, 0 ≤ κ1 ∧ κ1 < Real.exp (-1200) ∧
    ∃ κ2 : ℝ, 0 ≤ κ2 ∧
      κ2 ≤ κ1 * ((3500000 : ℝ) * 3500361 * (293 / 292) / (361 * 362)) ∧
    ∀ᶠ x : ℕ in atTop,
      |Real.log (3 * (x : ℝ)) *
          (∑ n ∈ Finset.Ioc x (2 * x), (zhangW h R lam n) ^ 2) -
        ((1168 : ℝ) / 293) * zhangMainTerm x C|
        ≤ κ1 * (((1168 : ℝ) / 293) * zhangMainTerm x C) := by
  sorry

end BoundedPrimeGap
