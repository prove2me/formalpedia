-- Prove2me | Theorems.hex_de.hex_e0.Thm_Loeffen2009_corollary4
-- name    : Loeffen2009.corollary4
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T23:08:21.286723+00:00
-- url     : https://prove2.me/theorems/dee07222-df36-5141-9014-e0ce959f47f9
-- title:
--   Corollary 4: equivalence with the classical barrier value
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Assume $W\in C^1(0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. Write $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Let $a^*$ denote the real supremum of the global minimisers of $d$ on $[0,\infty)$. Let $(a,b)\in C^*$. Then $a^*$ is the greatest minimiser of the scale derivative, and for every real $x$ the analytic value of the two-threshold policy equals the classical barrier-value function at level $b$: both are zero for $x<0$, equal to $W(x)/W'(b)$ for $0\le x\le b$, and equal to $x-b+W(b)/W'(b)$ for $x>b$. Moreover $d(a^*)<d(b)$.
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 9. The denominator in the first line of the manuscript's Corollary 4 is corrected from W(b) to W'(b), as required by Proposition 3 and the stated barrier equivalence.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.corollary4
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (p : ℝ × ℝ) (hp : p ∈ Loeffen2009.minimisers W β) :
    IsGreatest (Loeffen2009.scaleMinimisers W) (Loeffen2009.aStar W) ∧
      (∀ x : ℝ, Loeffen2009.analyticValue W β p.1 p.2 x = barrierValue W p.2 x) ∧
      scaleDeriv W (Loeffen2009.aStar W) < scaleDeriv W p.2 := by sorry
