-- Prove2me | Theorems.hex_f7.hex_75.Thm_Loeffen2008_Full_proposition_one
-- name    : Loeffen2008.Full.proposition_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:58:12.795879+00:00
-- url     : https://prove2.me/theorems/f7756e0f-b287-52aa-b6dd-c7dc5c6676f1
-- title:
--   Proposition 1: value of a barrier strategy
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Assume $W\in C^1(0,\infty)$. For each barrier $a\geq0$ and initial reserve $x\geq0$, the barrier strategy $\pi_a$ is admissible, and its expected discounted dividends before ruin are
--   $$v_{\pi_a}(x)=\begin{cases}W(x)/d(a),&0\leq x\leq a,\\ x-a+W(a)/d(a),&x>a,\end{cases}$$
--   where $d(a)=W'(a)$ for $a>0$ and $d(0)=\liminf_{y\downarrow0}W'(y)$. The quotient by an infinite derivative is interpreted as zero, with the remaining quotient conventions given by the barrier-value definition.
-- source:
--   R. L. Loeffen (2008), https://arxiv.org/pdf/0811.1862, reprint p. 4, Proposition 1.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.proposition_one
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ a x : ℝ, 0 ≤ a → 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) := by sorry
