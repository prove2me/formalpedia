-- Prove2me | Theorems.hex_f7.hex_64.Thm_UniformKIV_bootstrap_abstract_bound
-- name    : UniformKIV.bootstrap_abstract_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:37:38.014632+00:00
-- url     : https://prove2.me/theorems/f7644771-612a-5a9c-9059-c68d801efa59
-- title:
--   Abstract bound for the anti-symmetric multiplier bootstrap (Proposition B.1, kernel form)
-- statement:
--   Let $H$ be a separable real Hilbert space and let $\Sigma:H\to H$ be a bounded, symmetric, positive semidefinite operator. Let $\nu$ be a centred Gaussian law on $H$ with covariance $\Sigma$. Fix $n\ge1$, an orthonormal family $v_1,\dots,v_k$ in $H$ with orthogonal projection $\Pi=\sum_{a}v_a\otimes v_a^*$, and $\eta\in(0,1)$.
--
--   For data $u=(u_1,\dots,u_n)\in H^n$ write $\bar u=\frac1n\sum_i u_i$ and define:
--
--   1. the projected covariance error $\Delta_1(u)=\Big(\sum_{a,b=1}^k\big(\hat S_{ab}(u)-\langle v_a,\Sigma v_b\rangle\big)^2\Big)^{1/2}$, where $\hat S_{ab}(u)=\frac1n\sum_i\langle v_a,u_i\rangle\langle v_b,u_i\rangle-\langle v_a,\bar u\rangle\langle v_b,\bar u\rangle$ is the projected centred empirical covariance;
--   2. the empirical tail $T(u)=\frac1n\sum_i\|u_i-\Pi u_i\|^2$;
--   3. the population tail $t=\int\|z-\Pi z\|^2\,d\nu(z)$.
--
--   Then there is a Markov kernel assigning to each $u$ a joint law of a multiplier matrix $h=(h_{ij})_{i,j\le n}$ and an element $Z\in H$, with the $h_{ij}$ i.i.d. $N(0,1)$ and $Z\sim\nu$, such that for every $u$, with probability at least $1-3\eta$ under the kernel,
--
--   $$\Big\|\frac1n\sum_{i,j}h_{ij}\frac{u_i-u_j}{\sqrt2}-Z\Big\|\le\Big(3+\sqrt{2\log(1/\eta)}\Big)\Big(k^{1/4}\Delta_1(u)^{1/2}+T(u)^{1/2}+t^{1/2}\Big).$$
--
--   Given $u$, the bootstrap process $\frac1n\sum_{i,j}h_{ij}(u_i-u_j)/\sqrt2$ is Gaussian with covariance $\hat\Sigma=E_n(u\otimes u^*)-\bar u\otimes\bar u^*$. The statement couples it with the Gaussian of covariance $\Sigma$: the projected parts are driven by a common standard Gaussian vector, whose discrepancy is controlled by the Powers–Størmer inequality, and the components orthogonal to the projection are bounded by Gaussian norm tails. Combined with a covariance estimation bound it yields the bootstrap coupling theorem.
--
--   **Formalization Note.** Conditional statements given the data are expressed by a measurable kernel in $u$ with prescribed marginals. Compared with the source, $\Delta_1$ is computed for the compressions $\Pi\hat\Sigma\Pi$ and $\Pi\Sigma\Pi$ (written in the coordinates $v_a$), the tail term uses $\operatorname{tr}(\Pi^\perp\hat\Sigma\Pi^\perp)\le T(u)$ and $\operatorname{tr}(\Pi^\perp\Sigma\Pi^\perp)=t$, and the Gaussian norm bound used is $\sqrt{\tau}+(2+\sqrt{2\log(1/\eta)})s$, which gives the factor $3+\sqrt{2\log(1/\eta)}$ in place of $1+\sqrt{2\log(1/\eta)}$.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v4, https://arxiv.org/abs/2302.06578, Appendix B, Proposition B.1 (Abstract bound, p. 46), with Lemma B.5 (Covariance alignment, p. 45), Lemma E.3 (Gaussian norm bound, p. 53), Lemma E.4 (Powers–Størmer, p. 54) and Lemma E.6 (Simplified Strassen's lemma, p. 54).

import Mathlib
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.bootstrap_abstract_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (Sig : H →L[ℝ] H) (hsym : ∀ x y : H, ⟪Sig x, y⟫_ℝ = ⟪x, Sig y⟫_ℝ)
    (hpos : ∀ x : H, 0 ≤ ⟪x, Sig x⟫_ℝ) (ν : Measure H) (hν : IsGaussianWithCov ν Sig)
    (n k : ℕ) (hn : 1 ≤ n) (v : Fin k → H) (hv : Orthonormal ℝ v)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ κ : Kernel (Fin n → H) ((Fin n → Fin n → ℝ) × H), IsMarkovKernel κ ∧
      (∀ u, (κ u).map Prod.fst = multLaw n) ∧ (∀ u, (κ u).map Prod.snd = ν) ∧
      ∀ u : Fin n → H,
        (κ u {q | (3 + Real.sqrt (2 * Real.log (1 / η))) *
            ((k : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.sqrt (∑ a, ∑ b,
                ((n : ℝ)⁻¹ * ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ -
                  ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ -
                  ⟪v a, Sig (v b)⟫_ℝ) ^ 2)) +
              Real.sqrt ((n : ℝ)⁻¹ * ∑ i, ‖u i - ∑ a, ⟪v a, u i⟫_ℝ • v a‖ ^ 2) +
              Real.sqrt (∫ z, ‖z - ∑ a, ⟪v a, z⟫_ℝ • v a‖ ^ 2 ∂ν)) <
          ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2‖}).toReal ≤ 3 * η := by sorry
