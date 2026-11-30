-- Prove2me | Theorems.hex_ed.hex_b2.Thm_AvramDividend_BailOut_scale_zero_of_bv
-- name    : AvramDividend.BailOut.scale_zero_of_bv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:41:00.470392+00:00
-- url     : https://prove2.me/theorems/edb2b186-e2e5-5a06-b8e2-00f5c4aa7ef6
-- title:
--   $W^{(q)}(0)=1/d$ in the bounded-variation case
-- statement:
--   Value of the scale function at zero in the bounded-variation case.
--
--   Let $X$ be a spectrally negative Lévy process satisfying the standing assumptions, with bounded variation: $\sigma=0$ and $\int_{(-1,0)}|y|\,\nu(dy)<\infty$, so that $X_t=dt-S_t$ with drift $d=c-\int_{(-1,0)}y\,\nu(dy)$ and $S$ a driftless subordinator. Let $q>0$ and let $W=W^{(q)}$ be the $q$-scale function. Then $d>0$ and
--
--   $$
--   W(0)=\frac1d .
--   $$
--
--   The drift is positive because $X$ does not have monotone paths. The value $W(0)=\lim_{\theta\to\infty}\theta\int_0^\infty e^{-\theta y}W(y)\,dy=\lim_{\theta\to\infty}\theta/(\psi(\theta)-q)$ follows from the Laplace transform (3.4), since $\psi(\theta)/\theta\to d$.
-- source:
--   Avram, Palmowski, Pistorius (2007), Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Section 3 (scale functions), p. 5-6; Lemma 2

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem scale_zero_of_bv {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (hBV : Lv.triplet.BoundedVariation) :
    0 < Lv.triplet.drift ∧ W 0 = 1 / Lv.triplet.drift := by sorry

end AvramDividend.BailOut
