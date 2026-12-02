-- Prove2me | Theorems.hex_e3.hex_d0.Thm_SmoothAmbEq_Gaussian_appendix_E_tilted_mean
-- name    : SmoothAmbEq.Gaussian.appendix_E_tilted_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:00:55.58419+00:00
-- url     : https://prove2.me/theorems/e3d0149d-5703-5c1f-b40e-c346c211dc0f
-- title:
--   Tilted Gaussian mean in the proof of Lemma 5.3: $\mathbf E[Ze^{\alpha f^Z}]/\mathbf E[e^{\alpha f^Z}]$ and $\pi_A$
-- statement:
--   Let $t\in[0,T]$, $\beta\in\mathbb R$, and let $f^z(t,\beta)=\frac12m_1\beta^2+m_2\beta z+\frac12m_3z^2+m_4\beta+m_5z+m_6$ be the quadratic (5.9), with $m_i=m_i(t)$ arbitrary real coefficients. Let $Z\sim N(\beta,\zeta(t))$, which is the conditional law of $Z$ given $\beta_t=\beta$, and assume $\zeta(t)^{-1}-\alpha m_3(t)>0$.
--
--   **Claim.**
--   $$\frac{\mathbf E\big[Ze^{\alpha f^Z(t,\beta)}\big]}{\mathbf E\big[e^{\alpha f^Z(t,\beta)}\big]}=\frac{\zeta(t)^{-1}\beta+\alpha m_2(t)\beta+\alpha m_5(t)}{\zeta(t)^{-1}-\alpha m_3(t)},$$
--   and consequently
--   $$\pi_A(t,\beta):=\frac{\mathbf E\big[Ze^{\alpha f^Z(t,\beta)}\big]}{\mathbf E\big[e^{\alpha f^Z(t,\beta)}\big]}-\beta=\frac{\alpha m_2(t)+\alpha m_3(t)}{\zeta(t)^{-1}-\alpha m_3(t)}\,\beta+\frac{\alpha m_5(t)}{\zeta(t)^{-1}-\alpha m_3(t)}.$$
--
--   This is the Gaussian computation in the last part of the proof of Lemma 5.3 (Appendix E). There the maximizer $\hat\pi$ of the quadratic in (5.14) is shown to coincide with $\pi^*$. The term $\pi_A$ is the first correction term in the decomposition (E.3) of $\hat\pi$. By (5.11), $rm_2+rm_3+m_5=0$, so it equals $\frac{\alpha m_2+\alpha m_3}{\zeta^{-1}-\alpha m_3}(\beta-r)$.
--
--   **Formalization Note** Expectations under $N(\beta,\zeta(t))$ are Bochner integrals against `gaussianReal β (ζ t).toNNReal`. The condition $\zeta(t)^{-1}-\alpha m_3(t)>0$ is the one guaranteed by Proposition 5.4 under the hypotheses of Theorem 5.5, and it makes both expectations finite.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix E (Proof of Lemma 5.3), the display after (E.3) [label equ:piAB]: 'By Z|(β_t=β) ∼ N(β,ζ(t)), ζ(t)^{-1} − αm₃(t) > 0 and Lemma C.2, E[Ze^{αf^Z}]/E[e^{αf^Z}] = (ζ(t)^{-1}β + αm₂(t)β + αm₅(t))/(ζ(t)^{-1} − αm₃(t))', and the formula for π_A(t,x,β) that follows

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SmoothAmbEq.Gaussian

/-- Appendix E (proof of Lemma 5.3, optimality of `π*`): for `Z ∼ N(β, ζ(t))` and
`ζ(t)⁻¹ - α m₃(t) > 0`, the tilted mean is
`E[Z e^{α f^Z(t,β)}] / E[e^{α f^Z(t,β)}] = (ζ(t)⁻¹β + α m₂(t)β + α m₅(t)) / (ζ(t)⁻¹ - α m₃(t))`,
hence `π_A = (that ratio) - β = ((α m₂ + α m₃)β + α m₅) / (ζ⁻¹ - α m₃)`. -/
theorem appendix_E_tilted_mean (M : Model) (c : Coeffs) (t β : ℝ) (ht : 0 ≤ t)
    (hpos : 0 < (M.ζ t)⁻¹ - M.α * c.m₃ t) :
    (∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
        / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
      = ((M.ζ t)⁻¹ * β + M.α * c.m₂ t * β + M.α * c.m₅ t) / ((M.ζ t)⁻¹ - M.α * c.m₃ t) ∧
    (∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
        / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal)) - β
      = ((M.α * c.m₂ t + M.α * c.m₃ t) * β + M.α * c.m₅ t) / ((M.ζ t)⁻¹ - M.α * c.m₃ t) := by
  sorry

end SmoothAmbEq.Gaussian
