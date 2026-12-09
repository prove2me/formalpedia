-- Prove2me | Theorems.hex_fd.hex_63.Thm_Noba2021_Bridges_rightAveragedGeneratorOccupationConverges
-- name    : Noba2021.Bridges.rightAveragedGeneratorOccupationConverges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:41:53.477509+00:00
-- url     : https://prove2.me/theorems/fd6313d1-a30c-5acb-96f4-955afea4e5b7
-- title:
--   Smoothed generator occupation converges on finite horizons
-- statement:
--   Right continuity gives convergence along the actual reserve, and compact shifted windows give a common dominating bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.rightAveragedGeneratorOccupationConverges {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω×ℝ → ℝ) (hY : Measurable Y)
    (q B T : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hBY : ∀ᵐ ω ∂P, ∀ t∈Ioc (0:ℝ) T,Y (ω,t)∈Icc 0 B)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hR : ∀ x≥0, ContinuousWithinAt g (Ici x) x)
    (hBound : ∀ B≥0, ∃ C≥0, ∀ x∈Icc (0:ℝ) B, |g x| ≤ C) :
    let ε (n : ℕ) := 1/((n:ℝ)+1)
    let A (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := (∫ s in ε n..2*ε n,f (x+s))/ε n
    let G (n : ℕ) := A n (A n (A n g))
    Tendsto (fun n => ∫ ω, ∫ s in Ioc (0:ℝ) T, Real.exp (-q*s)*G n (Y (ω,s)) ∂volume ∂P)
      atTop (𝓝 (∫ ω, ∫ s in Ioc (0:ℝ) T, Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P)) := by sorry
