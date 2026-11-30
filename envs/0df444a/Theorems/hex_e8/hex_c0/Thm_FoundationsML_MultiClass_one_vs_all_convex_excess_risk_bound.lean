-- Prove2me | Theorems.hex_e8.hex_c0.Thm_FoundationsML_MultiClass_one_vs_all_convex_excess_risk_bound
-- name    : FoundationsML.MultiClass.one_vs_all_convex_excess_risk_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:43:40.418007+00:00
-- url     : https://prove2.me/theorems/e8c02c59-0b82-58db-a43a-10f85826d82c
-- title:
--   One-vs-all with convex $\varphi$: $\ell(T f)-\ell_B\le c_\varphi(\Delta R)^{1/2}$ (Zhang, Theorem 11, with $\varphi'(0)<0$)
-- statement:
--   This is Theorem 11 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3, p. 1236), with the hypothesis $\varphi'(0)<0$ stated explicitly. It is a quantitative consistency bound for the one-vs-all method with a general differentiable convex loss: the excess $0$–$1$ risk is at most $c_\varphi$ times the square root of the excess surrogate risk.
--
--   **Setting.** Let $\varphi:\mathbb R\to\mathbb R$ be convex, differentiable and bounded below, with $\varphi'(0)<0$. The one-vs-all method (14) uses the loss $\Phi_y(f)=\varphi(f_y)+\sum_{c\neq y}\varphi(-f_c)$. For conditional class probabilities $q\in\Lambda_K$, its conditional risk (15) is
--   $$
--   W(q,f)=\sum_{c=1}^K\big[q_c\varphi(f_c)+(1-q_c)\varphi(-f_c)\big] .
--   $$
--   Let
--   $$
--   V_\varphi(q)=\inf_{f\in\mathbb R}\big[q\varphi(f)+(1-q)\varphi(-f)\big],\qquad q\in[0,1].
--   $$
--   Let $\mu$ be the distribution of $X$ and $\eta_c(x)=P(Y=c\mid X=x)$. For a score function $f:\mathcal X\to\mathbb R^K$, let $T(x)$ be a measurable selection of a class maximizing $f(x)$. Write:
--
--   1. $\Delta W(x)=\sum_c\big[\eta_c\varphi(f_c)+(1-\eta_c)\varphi(-f_c)-V_\varphi(\eta_c)\big](x)$ for the pointwise excess surrogate risk;
--   2. $e(x)=\max_c\eta_c(x)-\eta_{T(x)}(x)$ for the pointwise excess classification error, so that $\int e\,d\mu=\ell(T(f))-\ell_B$.
--
--   **Statement.**
--
--   1. $V_\varphi$ is concave on $[0,1]$.
--   2. Assume there is $c_\varphi>0$ with
--   $$
--   (q-q')^2\le c_\varphi^2\Big(2V_\varphi\big(\tfrac{q+q'}2\big)-V_\varphi(q)-V_\varphi(q')\Big)\qquad(q,q'\in[0,1]).
--   $$
--   Then pointwise $0\le e(x)$ and $e(x)^2\le c_\varphi^2\,\Delta W(x)$. If $\Delta W$ is integrable, then
--   $$
--   \ell(T(f))-\ell_B=\int e\,d\mu\ \le\ c_\varphi\Big(\int\Delta W\,d\mu\Big)^{1/2}.
--   $$
--
--   For the least-squares loss, $V_\varphi(q)=4q(1-q)$ and one may take $c_\varphi=1/\sqrt2$ (Remark 12).
--
--   **Remark on hypotheses.** The paper assumes Theorem 9's hypotheses (convex, bounded below, differentiable, $\varphi(z)<\varphi(-z)$ for $z>0$) and claims that they imply $\varphi'(0)<0$. They do not; $\varphi(z)=e^{-z}+z$ is a counterexample. Here $\varphi'(0)<0$ is assumed, and the symmetry condition is not needed.
--
--   **Formalization Note.** The excess surrogate risk enters through its pointwise form $\Delta W$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1236, Theorem 11 and its proof (hypothesis phi'(0)<0 made explicit; the paper's claim that it follows from Theorem 9's assumptions is false)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset

theorem one_vs_all_convex_excess_risk_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) (η : X → Fin K → ℝ) (hη0 : ∀ x c, 0 ≤ η x c)
    (hη1 : ∀ x, ∑ c, η x c = 1) (hηm : ∀ c, Measurable fun x => η x c)
    (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ)
    (hbdd : BddBelow (Set.range φ)) (hd0 : deriv φ 0 < 0)
    (V : ℝ → ℝ) (hV : ∀ q, V q = ⨅ s : ℝ, (q * φ s + (1 - q) * φ (-s)))
    (cφ : ℝ) (hcφ : 0 < cφ)
    (hc : ∀ q q' : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ q' → q' ≤ 1 →
      (q - q') ^ 2 ≤ cφ ^ 2 * (2 * V ((q + q') / 2) - V q - V q'))
    (f : X → Fin K → ℝ)
    (T : X → Fin K) (hTm : Measurable T) (hT : ∀ x c, f x c ≤ f x (T x)) :
    let ΔW : X → ℝ := fun x =>
      ∑ c, ((η x c * φ (f x c) + (1 - η x c) * φ (-f x c)) - V (η x c))
    let e : X → ℝ := fun x =>
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x (T x)
    ConcaveOn ℝ (Set.Icc 0 1) V ∧
    (∀ x, 0 ≤ e x ∧ e x ^ 2 ≤ cφ ^ 2 * ΔW x) ∧
    (Integrable ΔW μ → ∫ x, e x ∂μ ≤ cφ * Real.sqrt (∫ x, ΔW x ∂μ)) := by sorry

end FoundationsML.MultiClass
