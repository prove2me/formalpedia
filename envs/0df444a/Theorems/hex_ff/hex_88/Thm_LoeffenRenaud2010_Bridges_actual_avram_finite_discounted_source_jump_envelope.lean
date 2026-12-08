-- Prove2me | Theorems.hex_ff.hex_88.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_discounted_source_jump_envelope
-- name    : LoeffenRenaud2010.Bridges.actual_avram_finite_discounted_source_jump_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:49:44.073203+00:00
-- url     : https://prove2.me/theorems/ff887b88-470d-5222-8d61-ea4c83ab204d
-- title:
--   The actual source discounted large-jump sum has finite expectation
-- statement:
--   Apply the finite-horizon large jump compensation formula and use exponential discounting in the time marginal.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

open AvramDividend.Classical

theorem LoeffenRenaud2010.Bridges.actual_avram_finite_discounted_source_jump_envelope {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hmean : LoeffenRenaud2010.finiteMean X.ν) (a : ℝ) (ha : 0 < a) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧ (∫⁻ w, B w ∂P) < ⊤ ∧
      ∀ w,
        let j := fun t : ℝ≥0 => X.X t w - Function.leftLim (fun s => X.X s w) t
        B w = ∫⁻ p, ((Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2) *
          ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
          ∂((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ j s ≠ 0}).map (fun s => (s,j s))) := by
  sorry
