-- Prove2me | Theorems.hex_e8.hex_c1.Thm_RefractedLevy2010_Bridges_compensatedIntegralVariance
-- name    : RefractedLevy2010.Bridges.compensatedIntegralVariance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:19:04.83886+00:00
-- url     : https://prove2.me/theorems/e8c140a2-046e-591e-a3c4-90e754baef7b
-- title:
--   Exact variance of compensated Poisson integrals under subtraction
-- statement:
--   Exact variance of compensated Poisson integrals under subtraction.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

theorem RefractedLevy2010.Bridges.compensatedIntegralVariance {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Nonempty E]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : Measure E} [SigmaFinite m]
    {K : ℕ → Ω → ℕ} {J : ℕ → ℕ → Ω → E}
    (hd : IsPoissonPointFamily K J m P)
    (f g : E → ℝ) (hf : MemLp f 2 m) (hg : MemLp g 2 m)
    (X Y : Ω → ℝ)
    (hX : X =ᵐ[P] (compensatedPoissonIntegral hd (hf.toLp f) : Ω → ℝ))
    (hY : Y =ᵐ[P] (compensatedPoissonIntegral hd (hg.toLp g) : Ω → ℝ)) :
    Integrable (fun ω => (X ω-Y ω)^2) P ∧
      (∫ ω,(X ω-Y ω)^2 ∂P) = ((eLpNorm (fun z => f z-g z) 2 m)^2).toReal  := by sorry
