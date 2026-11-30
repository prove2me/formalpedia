-- Prove2me | Theorems.hex_f6.hex_a6.Thm_Loeffen2009_proposition3
-- name    : Loeffen2009.proposition3
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:55:42.443744+00:00
-- url     : https://prove2.me/theorems/f6a6ba08-7aba-5854-a3d3-b2e33cf5bfbc
-- title:
--   Proposition 3: minimising threshold pairs and first-order equations
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Assume $W\in C^1(0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. Then $C^*$ is nonempty. For every $(a,b)\in C^*$, $$W'(b)=g(a,b),\qquad a=0\ \text{or}\ W'(a)=W'(b).$$
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 8–9.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.proposition3
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    (Loeffen2009.minimisers W β).Nonempty ∧
      ∀ p ∈ Loeffen2009.minimisers W β,
        deriv W p.2 = Loeffen2009.ratio W β p ∧
        (p.1 = 0 ∨ deriv W p.1 = deriv W p.2) := by sorry
