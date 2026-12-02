-- Prove2me | Theorems.hex_eb.hex_2a.Thm_SmoothAmbEq_Gaussian_appendix_F_eq_F_9
-- name    : SmoothAmbEq.Gaussian.appendix_F_eq_F_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:11:52.131332+00:00
-- url     : https://prove2.me/theorems/eb2aacc9-0fe2-51a6-b435-7d5cd7351f0b
-- title:
--   (F.9): $\hat m_3=\zeta(T)^{-1}e^{\hat m_2/(1+\hat m_2)}(1+\hat m_2)^{\alpha/(\alpha-1)}(1+\alpha\hat m_2)^{-1/(\alpha-1)}$
-- statement:
--   Let $(m_2,m_3)$ solve the system (5.16) on $[0,T]$, with $\zeta(t)^{-1}-\alpha m_3(t)>0$. Put $\hat m_2(t)=\zeta(t)m_2(t)$ and $\hat m_3(t)=\zeta(t)^{-1}-\alpha m_3(t)$. Assume $\alpha\ne1$ and
--   $$1+\hat m_2(t)>0,\qquad 1+\alpha\hat m_2(t)>0,\qquad t\in[0,T].$$
--
--   **Claim.** For every $t\in[0,T]$,
--   $$\hat m_3(t)=\zeta(T)^{-1}\,e^{\frac{\hat m_2(t)}{1+\hat m_2(t)}}\,\big[1+\hat m_2(t)\big]^{\frac{\alpha}{\alpha-1}}\big[1+\alpha\hat m_2(t)\big]^{-\frac1{\alpha-1}}.$$
--
--   This is equation (F.9) in the proof of Proposition 5.4. It integrates the separable relation (F.8) between $\hat m_2$ and $\hat m_3$. Substituting it into (F.6) turns the system into the single autonomous equation (F.10) for $\hat m_2$, and from there into the ODE $\bar m_2'=\sigma^{-2}\zeta(T)\psi(\bar m_2)$ that defines $\Psi$ and leads to the closed form of Proposition 5.4(c).
--
--   **Formalization Note** The positivity of $1+\hat m_2$ and $1+\alpha\hat m_2$ is assumed. In the paper it is asserted in a footnote for $\alpha>\alpha^*$, and it follows from the bounds of Proposition 5.4. The terminal value $\hat m_3(T)=\zeta(T)^{-1}$ is used (the paper prints $\zeta(T)$ in (F.7)). Powers are real powers of positive bases.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix F (Proof of Proposition 5.4), case α ∉ {0,1}: equation (F.9) [label m2m4], obtained by integrating (F.8) [label m2m4n] from t to T

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set

namespace SmoothAmbEq.Gaussian

/-- Appendix F (proof of Proposition 5.4), equation (F.9): if `(m₂, m₃)` solves (5.16), `α ≠ 1`,
and `1 + m̂₂ > 0`, `1 + αm̂₂ > 0` on `[0, T]` (where `m̂₂ = ζ m₂`), then
`m̂₃(t) = ζ(t)⁻¹ - α m₃(t) = ζ(T)⁻¹ e^{m̂₂/(1+m̂₂)} (1 + m̂₂)^{α/(α-1)} (1 + αm̂₂)^{-1/(α-1)}`. -/
theorem appendix_F_eq_F_9 (M : Model) (m₂ m₃ : ℝ → ℝ) (h : SolvesODE516 M m₂ m₃)
    (hα : M.α ≠ 1)
    (h1 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.ζ t * m₂ t)
    (h2 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.α * (M.ζ t * m₂ t)) :
    ∀ t ∈ Icc 0 M.T, (M.ζ t)⁻¹ - M.α * m₃ t
      = (M.ζ M.T)⁻¹ * Real.exp (M.ζ t * m₂ t / (1 + M.ζ t * m₂ t))
        * (1 + M.ζ t * m₂ t) ^ (M.α / (M.α - 1))
        * (1 + M.α * (M.ζ t * m₂ t)) ^ (-(1 / (M.α - 1))) := by
  sorry

end SmoothAmbEq.Gaussian
