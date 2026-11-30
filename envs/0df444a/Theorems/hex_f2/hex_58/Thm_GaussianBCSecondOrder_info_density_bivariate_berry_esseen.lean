-- Prove2me | Theorems.hex_f2.hex_58.Thm_GaussianBCSecondOrder_info_density_bivariate_berry_esseen
-- name    : GaussianBCSecondOrder.info_density_bivariate_berry_esseen
-- status  : Open
-- author  : @Glitzy
-- created : 2026-11-27T16:49:38.90411+00:00
-- url     : https://prove2.me/theorems/f258c697-961d-4302-b188-85d44c118b25
-- title:
--   Lemma 4, eq. (58): bivariate Berry–Esseen bound for $(\iota_1,\iota_2)$
-- statement:
--   This is the bivariate normal approximation (58) of Lemma 4: a Berry–Esseen bound for the joint upper tail of the pair $(\iota_1,\iota_2)$, uniform over compact sets of power splits.
--
--   Let $S_1>S_2>0$ be the signal-to-noise ratios and $\rho\in[-1,1]$ the noise correlation coefficient. The noise pairs $(Z_{1,i},Z_{2,i})$, $i=1,\dots,n$, are i.i.d. centered Gaussian with variances $1/S_1$, $1/S_2$ and covariance $\rho/\sqrt{S_1S_2}$. Fix $\alpha\in(0,1)$ and deterministic vectors $u^n,v^n\in\mathbb R^n$ satisfying (48):
--
--   $$
--   \|u^n\|^2=n(1-\alpha),\qquad\|v^n\|^2=n\alpha,\qquad\langle u^n,v^n\rangle=0 .
--   $$
--
--   Put $x^n=u^n+v^n$, $Y_j^n=x^n+Z_j^n$, $s_j=\alpha+1/S_j$, and let $\varphi_n(y;t)$ be the density of $\mathcal N(0,tI_n)$ at $y\in\mathbb R^n$. The information densities (49) are
--
--   $$
--   \iota_0=\log\frac{\varphi_n(Y_1^n-u^n;s_1)}{\varphi_n(Y_1^n;1+1/S_1)},\qquad
--   \iota_1=\log\frac{\varphi_n(Y_1^n-x^n;1/S_1)}{\varphi_n(Y_1^n-u^n;s_1)},\qquad
--   \iota_2=\log\frac{\varphi_n(Y_2^n-u^n;s_2)}{\varphi_n(Y_2^n;1+1/S_2)} .
--   $$
--
--   Write $\mathsf C(x)=\tfrac12\log(1+x)$, $\mathsf V(x)=\frac{x(x+2)}{2(x+1)^2}$, $\mathsf V(x,y)=\frac{x(y+2)}{2(x+1)(y+1)}$, and
--
--   $$
--   C_0(\alpha)=\mathsf C(S_1)-\mathsf C(\alpha S_1),\quad C_1(\alpha)=\mathsf C(\alpha S_1),\quad C_2(\alpha)=\mathsf C\Big(\frac{(1-\alpha)S_2}{1+\alpha S_2}\Big),
--   $$
--
--   $$
--   V_0(\alpha)=\mathsf V(S_1)+\mathsf V(\alpha S_1)-2\mathsf V(\alpha S_1,S_1),\quad V_1(\alpha)=\mathsf V(\alpha S_1),\quad V_2(\alpha)=\mathsf V(S_2)+\mathsf V(\alpha S_2)-2\mathsf V(\alpha S_2,S_2).
--   $$
--
--   Let $V_{12}(\alpha,\rho)=\rho\big(\rho-2\sqrt{S_2/S_1}\big)\big(\mathsf V(\alpha S_1,\alpha S_2)-\mathsf V(\alpha S_1,S_2)\big)$, let $\Sigma_\alpha(\rho)$ be the matrix with diagonal entries $V_1(\alpha),V_2(\alpha)$ and off-diagonal entry $V_{12}(\alpha,\rho)$, and let $\Psi_{\alpha,\rho}(z_1,z_2)=\Pr(\mathsf Z_1\le z_1,\mathsf Z_2\le z_2)$ for $(\mathsf Z_1,\mathsf Z_2)\sim\mathcal N(0,\Sigma_\alpha(\rho))$.
--
--   **Lemma.** For every compact interval $[a,b]\subset(0,1)$ there is a constant $B<\infty$, depending only on $a$, $b$, $S_1$ and $S_2$, such that for every $n\ge3$, $\alpha\in[a,b]$, $\rho\in[-1,1]$ and every pair $u^n,v^n$ satisfying (48),
--
--   $$
--   \sup_{t_1,t_2\in\mathbb R}\Big|\Pr(\iota_1>t_1,\iota_2>t_2)-\Psi_{\alpha,\rho}\Big(\frac{nC_1(\alpha)-t_1}{\sqrt n},\frac{nC_2(\alpha)-t_2}{\sqrt n}\Big)\Big|\le\frac B{\sqrt n},
--   $$
--
--   where the probability is over the noise.
--
--   This is the joint Gaussian approximation that produces the function $\mathsf G_{\alpha,\rho}$ in the second-order region at interior points of the capacity boundary.
--
--   **Formalization Note** The statement is the third conjunct of the formal statement of Lemma 4, with the same binders; the interval is given by reals $0<a\le b<1$.
-- source:
--   Vincent Y. F. Tan, Second-Order Asymptotics for the Scalar Gaussian Broadcast Channel, arXiv:2611.01583v1 (3 Nov 2026), https://arxiv.org/abs/2611.01583, p. 11, Lemma 4, eq. (58), with eqs. (48), (49), (54)

import Definitions.hex_d8.hex_2d.Def_GaussianBCSecondOrder_Superposition

open MeasureTheory ProbabilityTheory Filter Topology

namespace GaussianBCSecondOrder
theorem info_density_bivariate_berry_esseen (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      ∃ B : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Icc a b, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
        ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v → ∀ t₁ t₂ : ℝ,
          |(noiseLaw S₁ S₂ ρ n).real {z | t₁ < info₁ S₁ α u v z ∧ t₂ < info₂ S₂ α u v z} -
              Psi S₁ S₂ α ρ ((n * C₁ S₁ α - t₁) / Real.sqrt n)
                ((n * C₂ S₂ α - t₂) / Real.sqrt n)| ≤ B / Real.sqrt n) := by sorry
end GaussianBCSecondOrder
