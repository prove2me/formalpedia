-- Prove2me | Theorems.hex_f2.hex_b9.Thm_Renaud2019_Parisian_Bridges_m4ArbitraryHistoryBellmanUpper
-- name    : Renaud2019.Parisian.Bridges.m4ArbitraryHistoryBellmanUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:56:39.847504+00:00
-- url     : https://prove2.me/theorems/f2b92a94-c542-51e4-a290-80289bf7b304
-- title:
--   Arbitrary history bellman upper
-- statement:
--   Bellman envelopes bound finite-grid policies using arbitrary stopped information at every node. The transition formula uses the observable post-payment state and elapsed discount, not a purported restart of the full policy; the continuation kernels act only on the Lévy increments.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_71.hex_fc.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingWeightedTransition
import Theorems.hex_8f.hex_b5.Thm_Renaud2019_Parisian_Bridges_m4FiniteBellmanTelescope
import Theorems.hex_f2.hex_3d.Thm_Renaud2019_Parisian_Bridges_m4BellmanStepExpectation
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

/-- Bellman envelopes bound finite-grid policies using arbitrary stopped
information at every node. The transition formula uses the observable
post-payment state and elapsed discount, not a purported restart of the
full policy; the continuation kernels act only on the Lévy increments. -/

theorem Renaud2019.Parisian.Bridges.m4ArbitraryHistoryBellmanUpper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (n : ℕ)
    (s : ℕ → Ω → ℝ≥0) (hS : ∀ i, IsStoppingTime 𝓕 (fun ω => (s i ω : WithTop ℝ≥0)))
    (w : ℕ → Ω → ℝ≥0∞) (hw : ∀ i, Measurable[(hS i).measurableSpace] (w i))
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable[(hS i).measurableSpace] (X i))
    (d : ℕ → Ω → ℝ) (hd : ∀ i, Measurable[(hS i).measurableSpace] (d i))
    (V : ℕ → ℝ → ℝ≥0∞)
    (G : ℕ → ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : ∀ i, Measurable (G i))
    (hStep : ∀ i < n, ∀ ω, w (i+1) ω*V (i+1) (X (i+1) ω) =
      w i ω * G i (X i ω-d i ω, fun u => L.X (s i ω+u) ω-L.X (s i ω) ω))
    (hBellman : ∀ i < n, ∀ ω, ENNReal.ofReal (d i ω) +
      (∫⁻ ξ, G i (X i ω-d i ω, fun u => L.X u ξ) ∂P) ≤ V i (X i ω)) :
    (∫⁻ ω, ∑ i ∈ Finset.range n, w i ω*ENNReal.ofReal (d i ω) ∂P) ≤
      ∫⁻ ω, w 0 ω * V 0 (X 0 ω) ∂P := by sorry
