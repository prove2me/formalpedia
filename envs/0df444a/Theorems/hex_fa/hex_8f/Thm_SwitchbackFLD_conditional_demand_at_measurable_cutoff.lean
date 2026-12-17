-- Prove2me | Theorems.hex_fa.hex_8f.Thm_SwitchbackFLD_conditional_demand_at_measurable_cutoff
-- name    : SwitchbackFLD.conditional_demand_at_measurable_cutoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:39:27.079709+00:00
-- url     : https://prove2.me/theorems/fa8fe72b-217c-5458-bca9-0a9c24881716
-- title:
--   Conditional demand at a measurable patience-dependent cutoff
-- statement:
--   Let a finite population have patience and value coordinates $g,v$. Suppose its weighted conditional demand $W(y,p)$ against a finite reference measure $\nu$ gives the correct purchase mass on every patience set at every fixed price, with an integrable constant bound. For a measurable nonnegative cutoff $z$, suppose $W(y,\cdot)$ is continuous at $z(y)$ almost everywhere. Then
--   $$
--   \mu\{z(g)\le v\}=\int W(y,z(y))\,d\nu(y).
--   $$
--
--   This identity permits conditional demands specified on fixed-price rectangles to be evaluated at the patience-dependent price thresholds in a switchback experiment.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix D.1 pp. 40–41, conditional purchase mass integrated over patience, using Assumption 4 on p. 12.

import Mathlib
open MeasureTheory Filter Topology Set

theorem SwitchbackFLD.conditional_demand_at_measurable_cutoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (g v : Ω → ℝ) (hg : Measurable g) (hv : Measurable v)
    (W : ℝ → ℝ → ℝ) (hW : ∀ p, Measurable (fun y => W y p))
    (H : ℝ) (bound : ∀ᵐ y ∂ν, ∀ p, |W y p| ≤ H)
    (rect : ∀ p A, MeasurableSet A → μ.real {ω | g ω ∈ A ∧ p ≤ v ω} = ∫ y in A, W y p ∂ν)
    (z : ℝ → ℝ) (hz : Measurable z) (hpos : ∀ y, 0 ≤ z y)
    (hc : ∀ᵐ y ∂ν, ContinuousAt (W y) (z y)) :
    AEStronglyMeasurable (fun y => W y (z y)) ν ∧
    μ.real {ω | z (g ω) ≤ v ω} = ∫ y, W y (z y) ∂ν := by sorry
