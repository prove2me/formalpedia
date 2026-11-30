-- Prove2me | Theorems.hex_fd.hex_d1.Thm_NullConeClock_survival_of_spectral_tails
-- name    : NullConeClock.survival_of_spectral_tails
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:00:46.586804+00:00
-- url     : https://prove2.me/theorems/fdd1be47-33b0-4b3c-9fff-a8ac035cb00b
-- title:
--   Clock survival from eventual tightness of the incoming spectral mass
-- statement:
--   Assume the incoming state is normalized and the damped states have both successive norm limits. For every $\varepsilon>0$, suppose some finite threshold $M\geq0$ leaves mass at most $\varepsilon$ above $M$ at all sufficiently advanced focusing cutoffs. Then the second limit equals the incoming state.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §5.1, conditional consequence of Eqs. (5.6)–(5.7) and Appendix C, Eq. (C.13). https://arxiv.org/html/2611.34924v1#S5.E7

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem NullConeClock.survival_of_spectral_tails {H κ : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {F : Filter κ} [F.NeBot] {Y : κ → Type*} [∀ k, MeasurableSpace (Y k)]
    (μk : ∀ k, Measure (Y k)) (u : ∀ k, Y k → ℝ)
    (hu : ∀ k, Measurable (u k)) (hu0 : ∀ k x, 0 ≤ u k x)
    (T : ∀ k, H →ₗᵢ[ℂ] Lp ℂ 2 (μk k))
    (Ω projected : H) (ψ : ℝ → H) (cut : ℝ → κ → H)
    (unit : ‖Ω‖ = 1)
    (damped : ∀ L, 0 < L → ∀ k, ∀ᵐ x ∂μk k,
      T k (cut L k) x = ((L / (L + u k x) : ℝ) : ℂ) * T k Ω x)
    (first : ∀ L, 0 < L → Tendsto (cut L) F (𝓝 (ψ L)))
    (second : Tendsto ψ atTop (𝓝 projected))
    (tight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in F, (∫ x in {x | M < u k x}, ‖T k Ω x‖ ^ 2 ∂μk k) ≤ ε) :
    projected = Ω := by sorry
