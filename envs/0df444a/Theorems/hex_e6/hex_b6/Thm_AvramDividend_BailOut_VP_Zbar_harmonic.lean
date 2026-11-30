-- Prove2me | Theorems.hex_e6.hex_b6.Thm_AvramDividend_BailOut_VP_Zbar_harmonic
-- name    : AvramDividend.BailOut.VP_Zbar_harmonic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:52:11.213515+00:00
-- url     : https://prove2.me/theorems/e6b6f106-b2b3-5517-a3ef-045b5c3556cc
-- title:
--   $(\Gamma-q)(\bar Z^{(q)}+\psi'(0+)/q)=0$ on $(0,\infty)$
-- statement:
--   The function $\bar Z^{(q)}+\psi'(0+)/q$ is $q$-harmonic for $X$ on the positive half-line.
--
--   Let $X$ be a spectrally negative Lévy process with triplet $(c,\sigma,\nu)$ that satisfies the standing assumptions (so $\mathbb E|X_1|<\infty$ and $\psi'(0+)=\mathbb E X_1$). Let $q>0$, let $W=W^{(q)}$ be the $q$-scale function, and put $Z(x)=1+q\int_0^xW$ and $\bar Z(x)=\int_0^x Z(z)\,dz$. Then for every $x>0$ the integrand defining $\Gamma\bar Z(x)$ is $\nu$-integrable, and
--
--   $$
--   (\Gamma-q)\Bigl(\bar Z+\frac{\psi'(0+)}{q}\Bigr)(x)=\Gamma\bar Z(x)-q\bar Z(x)-\psi'(0+)=0 .
--   $$
--
--   This is the analytic form of the martingale property behind Proposition 2. Together with the harmonicity of $Z^{(q)}$ it shows that the candidate value $\bar v_a$ satisfies $(\Gamma-q)\bar v_a=0$ on $(0,a)$.
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Proposition 2, proof of Lemma 5 (p. 21)

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem VP_Zbar_harmonic {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (x : ℝ) (hx : 0 < x) :
    Integrable (fun y => Zbar q W (x + y) - Zbar q W x -
        (if |y| < 1 then deriv (Zbar q W) x * y else 0)) Lv.triplet.ν ∧
      generator Lv.triplet (Zbar q W) x - q * (Zbar q W x + Lv.psiDerivZero / q) = 0 := by sorry

end AvramDividend.BailOut
