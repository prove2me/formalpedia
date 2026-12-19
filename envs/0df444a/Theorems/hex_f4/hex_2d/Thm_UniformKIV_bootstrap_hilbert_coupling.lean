-- Prove2me | Theorems.hex_f4.hex_2d.Thm_UniformKIV_bootstrap_hilbert_coupling
-- name    : UniformKIV.bootstrap_hilbert_coupling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:49:07.170482+00:00
-- url     : https://prove2.me/theorems/f42dc60e-17fd-5152-8d7b-6fd44aa4f7f5
-- title:
--   Gaussian coupling of the anti-symmetric multiplier bootstrap
-- statement:
--   There is an absolute constant $C>0$ with the following property. Let $H$ be a separable real Hilbert space, and let $\rho$ be a centred probability law on $H$ that is $a$-bounded, $\|U\|\le a$ almost surely for $U\sim\rho$. Put
--
--   $$\Sigma=E(U\otimes U^*),\qquad \sigma^2(m)=\sum_{s>m}\nu_s(\Sigma),$$
--
--   so that $\sigma^2(0)=\operatorname{tr}\Sigma$. Let $n\ge2$, $m\ge1$ and $\eta\in(0,1/2]$, and let $\nu$ be a centred Gaussian law on $H$ with covariance $\Sigma$.
--
--   Then there is a Markov kernel assigning to each data vector $u=(u_1,\dots,u_n)\in H^n$ a joint law of a multiplier matrix $h=(h_{ij})$ and an element $Z\in H$, with the $h_{ij}$ i.i.d. $N(0,1)$ and $Z\sim\nu$ for every $u$. With $U_1,\dots,U_n$ i.i.d. $\rho$ and $(h,Z)$ drawn from the kernel at $(U_1,\dots,U_n)$, the following holds with total probability at least $1-6\eta$:
--
--   $$\Big\|\frac1n\sum_{i=1}^n\sum_{j=1}^n h_{ij}\frac{U_i-U_j}{\sqrt2}-Z\Big\|\le C\log(2/\eta)^{3/2}\Big[m^{1/4}\Big(\frac{a^2\sigma^2(0)}{n}+\frac{a^4}{n^2}\Big)^{1/4}+\sigma(m)\Big].$$
--
--   Given the data, the anti-symmetric bootstrap process $\frac1n\sum_{i,j}h_{ij}(U_i-U_j)/\sqrt2$ is Gaussian with covariance the centred empirical covariance $\hat\Sigma=E_n(U\otimes U^*)-E_nU\otimes(E_nU)^*$. The theorem couples it with a Gaussian of the population covariance $\Sigma$, uniformly over the data. It is the engine of bootstrap validity for kernel ridge regression and for kernel instrumental variable regression.
--
--   **Formalization Note.** The total probability is the product law of the data composed with the kernel. The second marginal of the kernel is a prescribed Gaussian law $\nu$, which is equivalent to prescribing its covariance because a centred Gaussian law on a separable Hilbert space is determined by its covariance. The event is written in complement form with a strict inequality.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v4, https://arxiv.org/abs/2302.06578, Appendix B: Theorem B.1 (Bootstrap coupling, p. 47), proved from Proposition B.1 (Abstract bound, p. 46) and Lemma B.6 (Covariance estimation, p. 47); applied in Lob, Singh and Vijaykumar, arXiv:2511.21603v3, proof of Theorem H.1 (p. 97).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

universe u

theorem UniformKIV.bootstrap_hilbert_coupling :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
      (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ), (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ (n m : ℕ), 2 ≤ n → 1 ≤ m → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      ∀ ν : Measure H, IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∃ κ : ProbabilityTheory.Kernel (Fin n → H) ((Fin n → Fin n → ℝ) × H),
        ProbabilityTheory.IsMarkovKernel κ ∧ (∀ v, (κ v).map Prod.fst = multLaw n) ∧
        (∀ v, (κ v).map Prod.snd = ν) ∧
        (((Measure.pi (fun _ : Fin n => ρ)) ⊗ₘ κ) {q | C * Real.log (2 / η) ^ ((3 : ℝ) / 2) *
            ((m : ℝ) ^ ((1 : ℝ) / 4) *
                (a ^ 2 * localWidthSq (∫ x, outer x x ∂ρ) 0 / n + a ^ 4 / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) +
              localWidth (∫ x, outer x x ∂ρ) m) <
          ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.2.1 i j / Real.sqrt 2) • (q.1 i - q.1 j) - q.2.2‖}).toReal ≤
          6 * η := by sorry
