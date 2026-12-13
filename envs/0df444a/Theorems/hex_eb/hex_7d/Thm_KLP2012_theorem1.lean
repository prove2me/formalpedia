-- Prove2me | Theorems.hex_eb.hex_7d.Thm_KLP2012_theorem1
-- name    : KLP2012.theorem1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T18:44:43.197291+00:00
-- url     : https://prove2.me/theorems/eb7d201f-3582-5937-8cf2-b5ec1aa057b6
-- title:
--   Theorem 1: optimality of a refraction strategy
-- statement:
--   Let $X$ be a spectrally negative Lévy process with no monotone paths, Gaussian coefficient $\sigma$, and Lévy measure $\nu$ on positive jump magnitudes, with Laplace exponent $\psi$.Let $\delta>0$. If $X$ has bounded-variation paths, assume $\delta<c$, where $c=\gamma+\int_0^1z\nu(dz)$ is its bounded-variation drift. The filtration is completed and right-continuous.Fix discount rate $q>0$.Assume the Lévy measure has a completely monotone density on $(0,\infty)$.A dividend strategy is an adapted, left-continuous, nonnegative, nondecreasing cumulative process $L$. In this problem it is absolutely continuous, $L_t=\int_0^t\ell_s\,ds$, with a rate satisfying $0\le\ell_s\le\delta$. The controlled reserve is $U_t=x+X_t-L_t$, and ruin is $\sigma^\pi=\inf\{t>0:U_t<0\}$. Its value is $v_\pi(x)=\mathbb E_x[\int_0^{\sigma^\pi}e^{-qt}\ell_t\,dt]$. The optimal value is the supremum over this rate-constrained class.For threshold $b\ge0$, the refraction strategy pays at rate $\delta$ when its controlled reserve is above $b$ and zero when it is at or below $b$. Its reserve solves $dU_t=dX_t-\delta{\bf1}_{\{U_t>b\}}dt$. The existence and uniqueness of this strong solution under the standing condition is established in Kyprianou and Loeffen (2010), *Refracted Lévy processes*.Define $$h(b)=\varphi(q)e^{\varphi(q)b}\int_b^\infty e^{-\varphi(q)y}W^{(q)\prime}(y)\,dy=\varphi(q)\int_0^\infty e^{-\varphi(q)u}W^{(q)\prime}(u+b)\,du.$$ The value of refraction at level $b$ is $$v_b(x)=-\delta\int_0^{x-b}\mathbb W^{(q)}(y)\,dy+\frac{W^{(q)}(x)+\delta\int_b^x\mathbb W^{(q)}(x-y)W^{(q)\prime}(y)\,dy}{h(b)},\quad x\ge0,$$ and $v_b(x)=W^{(q)}(x)/h(b)$ for $x\le b$. If the Lévy measure has a completely monotone density, the admissible dividend strategies are absolutely continuous with rates bounded between zero and $\delta$, and the standing drift condition holds, then an optimal strategy is a refraction strategy. The optimal threshold is $b^*$, the largest global minimiser of $h$. The theorem is conditional on the strong solution of the refracted SDE, whose existence and uniqueness are established in the preceding refracted-process paper.
-- source:
--   A. E. Kyprianou, R. Loeffen and J.-L. Pérez (2012), Optimal control with absolutely continuous strategies for spectrally negative Lévy processes, Journal of Applied Probability 49(1), 150–166, DOI:10.1239/jap/1331216839. Published paper: https://people.bath.ac.uk/ak257/KLP12.pdf. TeX preprint v1 (13 August 2010): https://arxiv.org/abs/1008.2363. pp. 153, 160.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.theorem1
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (hU : RefractionFamily X δ b U)
    (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (refractionRate b δ (U x)) = refractionValue Wtilde W q δ φ b x) :
    RefractionOptimal X q δ b U := by sorry
