-- Prove2me | Theorems.hex_df.hex_fe.Thm_SFTvsICL_proposition_d_3
-- name    : SFTvsICL.proposition_d_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:13.164659+00:00
-- url     : https://prove2.me/theorems/dffe7453-fccd-528b-bf44-fd3afbf692df
-- title:
--   Proposition D.3 — closed forms of N_a(H) and Φ_a(H) under the errors (4.2)
-- statement:
--   Let the errors be (4.2) with $\alpha=1$, the type feasible, $R_{\rm ICL},R_{\rm SFT}>0$ and $H>0$. Then
--   $$N_{\rm SFT}(H)=\sqrt{\frac{2\tilde\sigma^2d}{R_{\rm SFT}H}},\qquad N_{\rm ICL}(H)=\max\Big\{0,\sqrt{\frac{2\tilde\sigma^2r}{R_{\rm ICL}H}}-\frac{2\tilde\sigma^2}{\zeta}\Big\}$$
--   are the unique minimizers. The minimal costs are $\Phi_{\rm SFT}(H)=2\sqrt{2\tilde\sigma^2dR_{\rm SFT}H}$ and
--   $$\Phi_{\rm ICL}(H)=(d-r)\tau+\begin{cases}r\zeta,&R_{\rm ICL}H\ge r\zeta^2/(2\tilde\sigma^2),\\[2pt]2\sqrt{2r\tilde\sigma^2R_{\rm ICL}H}-R_{\rm ICL}\frac{2\tilde\sigma^2}{\zeta}H,&\text{otherwise.}\end{cases}$$
--
--   Differences from the source:
--   - reading: N_SFT(H) = …, N_ICL(H) = … (the argmin) → for H > 0, N is a minimizer iff N equals the displayed value; reason: the argmin is a singleton (strict convexity, p. 17), so this is the printed equality
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - encoding: (4.2) with α = 1: E_SFT(N) = 2σ̃²d/N, lim_{N↓0} E_SFT(N) = +∞ (p. 17); Φ_a(H) = min_{N ≥ 0}, N_a(H) = argmin → err42 with E_SFT(0) = ⊤ if σ̃²d > 0 and 0 otherwise; Φ_a(H) is the EReal infimum over N ≥ 0; N_a(H) is the predicate IsOptN (N is a minimizer); reason: the limit value at N = 0; identical for N > 0; the infimum is the minimum where it is attained
--   - generalization: Section 4.2's standing Assumption 4.2, R_SFT > R_ICL (p. 17) → only R_ICL, R_SFT > 0; reason: the closed forms do not involve the comparison of the two rates; every instance with R_SFT > R_ICL > 0 is an instance of the Lean statement
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition D.3, pp. 50–51

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

namespace SFTvsICL

open scoped NNReal

/-- **Proposition D.3** (arXiv:2607.14371v1, pp. 50–51). For the errors (4.2) with `α = 1` and every
per-unit cost `H > 0`: the optimal sample sizes are unique,
`N_SFT(H) = √(2σ̃²d/(R_SFT H))` and `N_ICL(H) = max{0, √(2σ̃²r/(R_ICL H)) − 2σ̃²/ζ}`, and the minimal
costs are `Φ_SFT(H) = 2√(2σ̃²dR_SFT H)` and
`Φ_ICL(H) = (d − r)τ + rζ` if `R_ICL H ≥ rζ²/(2σ̃²)`,
`Φ_ICL(H) = (d − r)τ + 2√(2rσ̃²R_ICL H) − R_ICL(2σ̃²/ζ)H` otherwise. -/
theorem proposition_d_3 (t : UserType) (ht : IsFeasibleType t) (RI RS : ℝ) (hRI : 0 < RI)
    (hRS : 0 < RS) (H : ℝ) (hH : 0 < H) :
    (∀ N : ℝ≥0, IsOptN t RI RS .SFT H N ↔
        (N : ℝ) = Real.sqrt (2 * t.sigt ^ 2 * t.d / (RS * H))) ∧
    (∀ N : ℝ≥0, IsOptN t RI RS .ICL H N ↔
        (N : ℝ) = max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r / (RI * H)) - 2 * t.sigt ^ 2 / t.zeta)) ∧
    Phi t RI RS .SFT H = ((2 * Real.sqrt (2 * t.sigt ^ 2 * t.d * RS * H) : ℝ) : EReal) ∧
    Phi t RI RS .ICL H =
      (((t.d - t.r) * t.tau +
        (if t.r * t.zeta ^ 2 / (2 * t.sigt ^ 2) ≤ RI * H then t.r * t.zeta
         else 2 * Real.sqrt (2 * t.r * t.sigt ^ 2 * RI * H) - RI * (2 * t.sigt ^ 2 / t.zeta) * H) : ℝ)
        : EReal) := by sorry

end SFTvsICL
