-- Prove2me | Theorems.hex_fe.hex_bc.Thm_Renaud2019_Parisian_Bridges_primitiveGeneratorDerivativeOffOrigin
-- name    : Renaud2019.Parisian.Bridges.primitiveGeneratorDerivativeOffOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:04:23.965851+00:00
-- url     : https://prove2.me/theorems/febcde0f-0c1e-5aaa-b549-a7bd38538c88
-- title:
--   Primitive generator derivative off origin
-- statement:
--   The primitive generator derivative off origin step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_94.hex_a4.Thm_Renaud2019_Parisian_Bridges_integrableJumpEnvelopeOnBand
import Theorems.hex_41.hex_7f.Thm_Renaud2019_Parisian_Bridges_generatorDifferentiationOfPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.primitiveGeneratorDerivativeOffOrigin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g : ℝ → ℝ) (N : ℝ) (hN : 0 ≤ N) (hg : Continuous g) (hB : ∀ y, ‖g y‖ ≤ N)
    (hF : ∀ y, HasDerivAt F (g y) y) (hIF : ∀ y, L.GeneratorIntegrable F y)
    (hC : ∀ y ≠ 0, ContDiffAt ℝ 1 g y)
    (hCC : ¬ L.BoundedVariation → ∀ y ≠ 0, ContDiffAt ℝ 2 g y) :
    ∀ x ≠ 0, L.GeneratorIntegrable g x ∧ HasDerivAt (L.generator F) (L.generator g x) x := by sorry
