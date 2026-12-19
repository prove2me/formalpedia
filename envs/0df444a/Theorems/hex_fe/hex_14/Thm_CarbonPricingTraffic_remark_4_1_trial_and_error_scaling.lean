-- Prove2me | Theorems.hex_fe.hex_14.Thm_CarbonPricingTraffic_remark_4_1_trial_and_error_scaling
-- name    : CarbonPricingTraffic.remark_4_1_trial_and_error_scaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:43:23.431131+00:00
-- url     : https://prove2.me/theorems/fe140ee8-64ee-539d-99b6-3b1d43463b4f
-- title:
--   Trial-and-error scaling of a multi-pollutant price direction
-- statement:
--   This result extends trial-and-error carbon pricing to several pollutants priced along a fixed direction, the setting of Remark 4.1.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). Let $g_j\in\mathbb R^P$ be the constant emission factors of pollutant $j\in J$, with total emissions $G_j(x)=\sum_pg_{j,p}x_p$. Fix a price direction $w\in\mathbb R^J$ and write
--   $$\tilde g=\sum_jw_jg_j$$
--   for the weighted factor. The regulator charges $t\,w$, i.e. the price $t\,w_j$ for pollutant $j$, and targets the weighted budget $\sum_jw_jG_j\le b$. For every $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}\big(\tau+\sum_jtw_jg_j\big)$, and let $m$ be the minimal scaling $t\ge0$ at which every equilibrium meets the weighted budget.
--
--   Starting from $s_0=0$, the regulator updates the scaling from the observed weighted emissions:
--   $$s_{k+1}=\max\Big(0,\ s_k+\alpha\Big(\sum_jw_jG_j(x(s_k))-b\Big)\Big),\qquad\alpha>0,\quad\alpha\|\tilde g\|^2\le\mu.$$
--   Then $(s_k)$ is nondecreasing, never exceeds $m$, and converges to $m$.
--
--   So a fixed policy mix across pollutants can be calibrated in level by observed weighted emissions alone. The only model knowledge needed is a bound on $\|\tilde g\|^2/\mu$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Remark 4.1, p. 25 (weighted externality, search along a price direction); Section 7 (Conclusion), p. 40 (robust pricing rules)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Trial-and-error scaling of a multi-pollutant price direction** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Remark 4.1, p. 25: for
weights `w_j ≥ 0` and the weighted externality `G̃(x) = ⟨w, G(x)⟩`, Lemma 4.1 applies to the
weighted factors and allows a search along the price ray `λ = t · w`; Section 7, p. 40, robust
pricing rules). Let `τ` be `μ`-strongly monotone on the feasible set (`μ > 0`), `g_j` constant
emission factors of pollutant `j`, `w ∈ ℝ^J` a fixed price direction, `g̃ = ∑_j w_j g_j` the
weighted factor, `xs t ∈ WE(τ + ∑_j t w_j g_j)` for `t ≥ 0`, and `m` the minimal scaling `t ≥ 0`
such that every equilibrium at `t · w` has `∑_j w_j G_j ≤ b`. The regulator scales the direction by
trial and error, `s₀ = 0`, `s_{k+1} = max(0, s_k + α (∑_j w_j G_j(x(s_k)) − b))`, with `α > 0` and
`α ‖g̃‖² ≤ μ`. Then `s_k` is nondecreasing, `s_k ≤ m`, and `s_k → m`. -/
theorem remark_4_1_trial_and_error_scaling (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (w : J → ℝ) (b α : ℝ) (hα : 0 < α)
    (hαK : α * ∑ ip, (∑ j, w j * g j ip) ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE τ (Inst.constExt g) (t • w))
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE τ (Inst.constExt g) (t • w),
      ∑ j, w j * Inst.totalExt (Inst.constExt g) j y ≤ b} m)
    (s : ℕ → ℝ) (h0 : s 0 = 0)
    (hstep : ∀ k, s (k + 1) =
      max 0 (s k + α * (∑ j, w j * Inst.totalExt (Inst.constExt g) j (xs (s k)) - b))) :
    Monotone s ∧ (∀ k, s k ≤ m) ∧ Filter.Tendsto s Filter.atTop (nhds m) := by sorry

end CarbonPricingTraffic
