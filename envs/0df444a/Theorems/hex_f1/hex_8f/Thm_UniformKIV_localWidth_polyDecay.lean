-- Prove2me | Theorems.hex_f1.hex_8f.Thm_UniformKIV_localWidth_polyDecay
-- name    : UniformKIV.localWidth_polyDecay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:27:44.567629+00:00
-- url     : https://prove2.me/theorems/f18ff81a-c735-5701-b3a1-fa477ac78409
-- title:
--   Local width under polynomial spectral decay: $\sigma(A,m)\lesssim m^{1/2-1/(2\rho-2)}$
-- statement:
--   Let $A$ be a bounded operator on a real inner-product space with min–max eigenvalues $\nu_s(A)$, and suppose its spectrum decays polynomially: there are $1<\rho<2$ and constants $\omega>0$, $0<c_l\le c_u$ with
--
--   $$c_l\,\omega\, s^{-1/(\rho-1)}\le \nu_s(A)\le c_u\,\omega\, s^{-1/(\rho-1)}\qquad (s\ge1).$$
--
--   Then for every integer $m\ge1$ the squared local width $\sigma^2(A,m)=\sum_{s>m}\nu_s(A)$ and the local width $\sigma(A,m)=\sigma^2(A,m)^{1/2}$ satisfy
--
--   $$\sigma^2(A,m)\le c_u\,\omega\,\frac{\rho-1}{2-\rho}\,m^{1-1/(\rho-1)},\qquad \sigma(A,m)\le\Big(c_u\,\omega\,\frac{\rho-1}{2-\rho}\Big)^{1/2} m^{1/2-1/(2\rho-2)}.$$
--
--   This is the bound $\sigma(S_x,m)\lesssim_{\rho_x,\omega_x} m^{1/2-1/(2\rho_x-2)}$ used to optimize $Q_\bullet$ and $R_\bullet$ under polynomial decay in Appendix I.1. It turns the infimum over $m$ in $Q_\bullet$ into an explicit polynomial rate.
--
--   **Formalization Note.** The strict inequality $\rho<2$ is needed: at $\rho=2$ the eigenvalues decay like $1/s$ and the tail sum diverges. Under the mission's Table 3 restriction $2\rho_x<3+2\alpha-1/\iota$ with $\alpha\le1$ and $\iota\le1$, one always has $\rho_x<2$.
-- source:
--   Lob, Singh and Vijaykumar, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Appendix I.1 (p. 98): 'by Assumption G.1, σ(Sx,m) ≲ m^{1/2−1/(2ρx−2)}'; polynomial decay as in Section 3.2 (p. 16) and Assumptions G.1-G.2 (p. 89).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model

open scoped InnerProductSpace
open UniformKIV

theorem UniformKIV.localWidth_polyDecay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (ρ ω cl cu : ℝ) (hA : PolyDecay A ρ ω cl cu) (hρ : ρ < 2)
    (m : ℕ) (hm : 1 ≤ m) :
    localWidthSq A m ≤ cu * ω * ((ρ - 1) / (2 - ρ)) * (m : ℝ) ^ (1 - 1 / (ρ - 1)) ∧
    localWidth A m ≤
      Real.sqrt (cu * ω * ((ρ - 1) / (2 - ρ))) * (m : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * ρ - 2)) := by sorry
