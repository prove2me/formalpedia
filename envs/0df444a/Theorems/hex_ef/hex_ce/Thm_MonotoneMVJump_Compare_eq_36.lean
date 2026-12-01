-- Prove2me | Theorems.hex_ef.hex_ce.Thm_MonotoneMVJump_Compare_eq_36
-- name    : MonotoneMVJump.Compare.eq_36
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:36:08.121369+00:00
-- url     : https://prove2.me/theorems/efcef4ea-794b-5d6f-b9e9-1b2c8718e5e0
-- title:
--   (36), p. 22 — $H=-1/G$ solves the HJB equation of the auxiliary MV problem
-- statement:
--   Let $G=-e^{F}$ be the solution of the parabolic equation (20),
--   $$G_t+\alpha(z)G_z+\tfrac12 b(z)^2G_{zz}-\beta(z)b(z)^2\frac{G_z^2}{G}+\lambda(z)G=0,\qquad G(z,T)=-1,$$
--   in the bounded class of the paper, and put $H=-1/G$. Then $H$ solves the HJB equation (36) of the auxiliary mean–variance Problem 3:
--   $$H_t+\alpha(z)H_z+\tfrac12 b(z)^2H_{zz}-\big(1-\beta(z)\big)b(z)^2\frac{H_z^2}{H}-\lambda(z)H=0\quad\text{on }\mathbb R\times(0,T),\qquad H(z,T)=1 .$$
--   Here $\alpha(z)=a(z)-2\rho_W\frac{\mu(z)-r}{\Sigma(z)}\sigma(z)b(z)$, $\beta(z)=\frac{\bar\rho_W^2\sigma(z)^2+\int\gamma(z,p)^2\nu(dp)}{\Sigma(z)}$ and $\lambda(z)=\frac{(\mu(z)-r)^2}{\Sigma(z)}$.
--
--   This is the relation "$G=-1/H$" between the solutions of (20) and (36) that the paper uses to identify the MMV and MV strategies (p. 22).
--
--   **Formalization Note** Derivatives are Mathlib's `deriv` in each variable (`dt`, `dz`, `dzz`). The equation is asserted on the open time interval $(0,T)$, where the time derivative of $F$ is assumed to exist.
-- source:
--   B. Li, Z. Liang, L. Pang, Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model, arXiv:2211.14473v2, p. 22, equation (36) and the sentence after it (G = -1/H)

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare

/-- (36), p. 22: `H = −1/G` solves
`H_t + α H_z + ½ b² H_zz − (1 − β) b² H_z²/H − λ H = 0` on `ℝ × (0, T)`, `H(z, T) = 1`. -/
theorem eq_36 {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (G : ℝ → ℝ → ℝ)
    (hG : IsGSolution M G) :
    (∀ z : ℝ, ∀ s ∈ Set.Ioo 0 (M.T : ℝ),
      dt (Hf G) z s + M.alpha z * dz (Hf G) z s + 1 / 2 * M.b z ^ 2 * dzz (Hf G) z s
        - (1 - M.beta z) * M.b z ^ 2 * dz (Hf G) z s ^ 2 / Hf G z s - M.lam z * Hf G z s = 0) ∧
      ∀ z : ℝ, Hf G z M.T = 1 := by sorry

end MonotoneMVJump.Compare
