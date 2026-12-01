-- Prove2me | Theorems.hex_f3.hex_55.Thm_BenchmarkTracking_Verification_appendixA_f_closed_form
-- name    : BenchmarkTracking.Verification.appendixA_f_closed_form
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T05:20:02.211757+00:00
-- url     : https://prove2.me/theorems/f35590c5-bd4d-5960-b2f4-dc1be3640c18
-- title:
--   Closed form of $\mathbb E\int_0^\infty e^{-\rho s+\frac p{1-p}R^r_s}ds$ (function $f$ of Appendix A)
-- statement:
--   Let the model parameters satisfy the standing assumptions, let $\rho>0$ and $\rho>\frac{\alpha^2p}{2(1-p)}$, and write $k=\frac p{1-p}$. On a probability space carrying independent standard Brownian motions $B^0,B^1,B^2$, let $R^r$ be the reflected drifted Brownian motion (3.2),
--   $$
--   R^r_t=r+\Big(\frac{\alpha^2}2-\rho\Big)t+\alpha B^1_t+L^r_t\ge0 .
--   $$
--   Then for every $r\ge0$ the first expectation of (3.1) is finite and equals
--   $$
--   \mathbb E\Big[\int_0^\infty e^{-\rho s+kR^r_s}\,ds\Big]=\frac{2(1-p)^2}{2\rho(1-p)-\alpha^2p}\Big(e^{kr}+k\,e^{-r}\Big).
--   $$
--
--   Equivalently, $f(r):=\frac{1-p}p\beta^{-k}\,\mathbb E[\int_0^\infty e^{-\rho s+kR^r_s}ds]=C_1\beta^{-k}e^{kr}+C_2\beta e^{-r}$, which is the function $f$ of Appendix A: the solution of the ODE (A.9),
--   $$
--   -\rho f+\Big(\frac{\alpha^2}2-\rho\Big)f_r+\frac{\alpha^2}2f_{rr}+\frac{1-p}p\beta^{-k}e^{kr}=0,
--   $$
--   with $f_r(0)=0$ and without the exponentially growing homogeneous mode. It is the first-term part of the explicit form (3.9) in Lemma 3.2.
--
--   **Formalization Note** The expectation is the `lintegral` `expect1`, and the identity is stated in $[0,\infty]$ with `ENNReal.ofReal`; the right-hand side is nonnegative, so the identity includes finiteness.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, Appendix A, Sketch of Proof of Lemma 3.2, eq. (A.9) and the formula for f, p. 31; Lemma 3.2 (3.7), (3.9), (3.10), p. 9

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem appendixA_f_closed_form {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρp : M.alpha ^ 2 * M.p / (2 * (1 - M.p)) < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r : ℝ, 0 ≤ r →
      expect1 M ρ Pr B r =
        ENNReal.ofReal (2 * (1 - M.p) ^ 2 / (2 * ρ * (1 - M.p) - M.alpha ^ 2 * M.p) *
          (Real.exp (M.p / (1 - M.p) * r) + M.p / (1 - M.p) * Real.exp (-r))) := by sorry

end BenchmarkTracking.Verification
