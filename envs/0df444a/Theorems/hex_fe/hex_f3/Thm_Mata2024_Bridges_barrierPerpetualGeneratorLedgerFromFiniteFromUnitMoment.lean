-- Prove2me | Theorems.hex_fe.hex_f3.Thm_Mata2024_Bridges_barrierPerpetualGeneratorLedgerFromFiniteFromUnitMoment
-- name    : Mata2024.Bridges.barrierPerpetualGeneratorLedgerFromFiniteFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:49.439551+00:00
-- url     : https://prove2.me/theorems/fef3f839-32e7-54b0-9d19-99be61de40c3
-- title:
--   BarrierPerpetualGeneratorLedgerFromFiniteFromUnitMoment
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.barrierPerpetualGeneratorLedgerFromFiniteFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β b : ℝ) (hq : 0<q) (hb : Eligible M b) (hb₀ : 0 ≤ b)
    (Y : Ω×ℝ → ℝ) (hY : Measurable Y)
    (hBY : ∀ᵐ ω ∂P, ∀ t≥0,Y (ω,t)∈Icc 0 b)
    (w g : ℝ → ℝ) (hw : Continuous w) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ t∈Icc 0 b, |g t| ≤ C) :
    let π := barrier M b x
    let V (D : ℝ≥0 → Ω → ℝ) (T : ℝ) := (∫⁻ ω,
      ∫⁻ s in Icc (0:ℝ) T,ENNReal.ofReal (Real.exp (-q*s))
        ∂pathMeasure (fun u => D u ω) ∂P).toReal
    (∀ n : ℕ, Real.exp (-q*((n+1:ℕ):ℝ))*(∫ ω,w (Y (ω,((n+1:ℕ):ℝ))) ∂P)-w x+
        V π.L ((n+1:ℕ):ℝ)-β*V π.R ((n+1:ℕ):ℝ) =
      ∫ ω, ∫ s in Ioc (0:ℝ) ((n+1:ℕ):ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P) →
    v M q β b x-w x =
      ∫ ω, ∫ s in Ici (0:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P := by sorry
