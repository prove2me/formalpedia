-- Prove2me | Theorems.hex_f5.hex_77.Thm_WastefulSignaling_equation_6
-- name    : WastefulSignaling.equation_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:22.786379+00:00
-- url     : https://prove2.me/theorems/f5776752-e4e1-5b5a-9284-b5e710e5e06f
-- title:
--   Equilibrium cost (5) and waste formula (6) under multiplicative costs
-- statement:
--   For every separating equilibrium of a multiplicative environment satisfying Assumption 1 and every $\theta\in(0,\bar\theta\rangle$: $C(A(\theta),\theta)=D(A(\theta))S(\theta)=sS(\theta)\int_0^\theta \frac{B'(t)}{S(t)}dt$ (5) and $W(\theta)=\frac{S(\theta)}{B(\theta)}\int_0^\theta\frac{B'(t)}{S(t)}dt$ (6).
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: ∫₀^θ B′(t)/S(t) dt → Lebesgue interval integral of deriv B t / (S t).toReal; reason: Lean convention; the integrand is nonnegative and integrable, and the point t = 0 (S(0) possibly ∞) is null
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Equations (5)–(6), p. 8 (PDF p. 9)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open scoped ENNReal

namespace WastefulSignaling

/-- **Equations (5) and (6)** (Frankel and Kartik, How Wasteful is Signaling?,
arXiv:2601.14454v3, Equation (6), p. 8 (PDF p. 9)). Under multiplicative costs, equilibrium
costs are `C(A(θ), θ) = D(A(θ))S(θ) = s S(θ) ∫₀^θ B'(t)/S(t) dt` (5), and the waste ratio is
`W(θ) = C(A(θ), θ)/V(θ) = (S(θ)/B(θ)) ∫₀^θ B'(t)/S(t) dt` (6).

**Formalization Note.** For every separating equilibrium `A` of every multiplicative environment
satisfying Assumption 1 and every `θ ∈ (0, θ̄⟩` (including `θ = θ̄ < ∞`, where the paper extends
by continuity). `S(θ)` is finite at `θ > 0`; the integrand at the single point `t = 0` (where
`S(0)` may be `∞`) does not affect the integral. The integral is the Lebesgue (interval)
integral; `B'/S ≥ 0` is integrable on `[0, θ]` under the hypotheses. -/
theorem equation_6 (θbar : ℝ≥0∞) (s : ℝ) (B D : ℝ → ℝ) (S : ℝ → ℝ≥0∞)
    (henv : IsMultiplicativeEnv θbar s B D S) (A : ℝ → ℝ)
    (hA : IsSeparatingEqPure θbar (fun t => s * B t) (mulCost D S) A)
    (θ : ℝ) (hθ : θ ∈ posTypes θbar) :
    (mulCost D S (A θ) θ).toReal = D (A θ) * (S θ).toReal ∧
    (mulCost D S (A θ) θ).toReal =
      s * (S θ).toReal * ∫ t in (0 : ℝ)..θ, deriv B t / (S t).toReal ∧
    waste (fun t => s * B t) (mulCost D S) A θ =
      (S θ).toReal / B θ * ∫ t in (0 : ℝ)..θ, deriv B t / (S t).toReal := by sorry

end WastefulSignaling
