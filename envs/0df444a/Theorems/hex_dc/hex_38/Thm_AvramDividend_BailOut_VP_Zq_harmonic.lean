-- Prove2me | Theorems.hex_dc.hex_38.Thm_AvramDividend_BailOut_VP_Zq_harmonic
-- name    : AvramDividend.BailOut.VP_Zq_harmonic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:52:10.457351+00:00
-- url     : https://prove2.me/theorems/dc38612e-25f4-52e9-ab67-4233e72a05fb
-- title:
--   $(\Gamma-q)Z^{(q)}=0$ on $(0,\infty)$
-- statement:
--   The function $Z^{(q)}$ is $q$-harmonic for $X$ on the positive half-line.
--
--   Let $X$ be a spectrally negative Lévy process with triplet $(c,\sigma,\nu)$ that satisfies the standing assumptions of the paper. Let $q>0$, let $W=W^{(q)}$ be its $q$-scale function, and put
--
--   $$
--   Z(x)=1+q\int_0^x W(z)\,dz .
--   $$
--
--   Then for every $x>0$ the integrand defining $\Gamma Z(x)$ is $\nu$-integrable, and
--
--   $$
--   (\Gamma-q)Z(x)=\frac{\sigma^2}{2}Z''(x)+cZ'(x)+\int_{(-\infty,0)}\bigl[Z(x+y)-Z(x)-Z'(x)y\mathbf 1_{\{|y|<1\}}\bigr]\nu(dy)-qZ(x)=0 .
--   $$
--
--   This is the analytic counterpart of the martingale property of $e^{-q(t\wedge\tau)}Z^{(q)}(X_{t\wedge\tau})$ (eq. (3.7) of the paper). It is used in Lemma 5 and Theorem 1.
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, eq. (3.7), proofs of Lemma 4/5 (p. 21)

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem VP_Zq_harmonic {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (x : ℝ) (hx : 0 < x) :
    Integrable (fun y => Zq q W (x + y) - Zq q W x -
        (if |y| < 1 then deriv (Zq q W) x * y else 0)) Lv.triplet.ν ∧
      generator Lv.triplet (Zq q W) x - q * Zq q W x = 0 := by sorry

end AvramDividend.BailOut
