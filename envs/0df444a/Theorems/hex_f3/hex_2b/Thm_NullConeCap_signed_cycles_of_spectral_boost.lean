-- Prove2me | Theorems.hex_f3.hex_2b.Thm_NullConeCap_signed_cycles_of_spectral_boost
-- name    : NullConeCap.signed_cycles_of_spectral_boost
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:00:54.107251+00:00
-- url     : https://prove2.me/theorems/f32bf177-8d36-4040-829a-ed7f188cd6a3
-- title:
--   Divergence of signed complete-cycle amplitudes under a spectral boost bound
-- statement:
--   Let there be infinitely many cycles of the same positive finite length, with weights bounded below by a positive constant. For every nonempty finite union of whole cycles assume normalized states related by the spectral boost, with integrable second moment uniformly bounded by $B$. If $|\eta|\,\|O\|\sqrt B/\pi\leq\delta/4$ for $\delta>0$, write $W(P)$ for the total weight of a cut and $R(P)$ for the real expectation difference. Then $W(P)(R(P)-\delta/2)\to-\infty$ along these cuts.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Conditional cycle step toward §5.2, Eq. (5.38), using the spectral action and a uniform spread hypothesis motivated by Appendix D, Eq. (D.25). https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem NullConeCap.signed_cycles_of_spectral_boost {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure X} (T : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (s : X → ℝ)
    {Cycle : Type*} [Infinite Cycle] {r : ℕ}
    (hr : 0 < r) (weights : Cycle → Fin r → ℝ) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (floor : ∀ c j, m ≤ weights c j) (η s₀ B : ℝ) (O : H →L[ℂ] H)
    (v w : Finset Cycle → H)
    (unit : ∀ P, P.Nonempty → ‖v P‖ = 1 ∧ ‖w P‖ = 1)
    (phase : ∀ P, P.Nonempty → ∀ᵐ x ∂μ,
      T (w P) x = (Complex.exp (Complex.I * (((η / (2 * Real.pi)) * (s x - s₀) : ℝ) : ℂ))) * T (v P) x)
    (moment : ∀ P, P.Nonempty → Integrable (fun x => (s x - s₀) ^ 2 * ‖T (v P) x‖ ^ 2) μ)
    (spread : ∀ P, P.Nonempty → (∫ x, (s x - s₀) ^ 2 * ‖T (v P) x‖ ^ 2 ∂μ) ≤ B)
    (quarter : |η| * ‖O‖ / Real.pi * Real.sqrt B ≤ δ / 4) :
    Tendsto (fun P => (∑ c ∈ P, ∑ j, weights c j) *
      ((inner ℂ (w P) (O (w P))).re - (inner ℂ (v P) (O (v P))).re - δ / 2)) atTop atBot := by sorry
