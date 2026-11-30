-- Prove2me | Theorems.hex_f3.hex_1a.Thm_Loeffen2008_barrier_generator_nonpositive_of_strict_convex_scale_derivative
-- name    : Loeffen2008.barrier_generator_nonpositive_of_strict_convex_scale_derivative
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T20:46:27.849755+00:00
-- url     : https://prove2.me/theorems/f31aa96c-4478-5945-8dd0-7b086075b66e
-- title:
--   Loeffen (2008): generator comparison and candidate smoothness under strictly convex scale derivative
-- statement:
--   In the Avram standing model, suppose the positive-discount scale function is smooth on the positive half-line and has strictly convex derivative. Then the candidate satisfies the regularity alternative and the generator is integrable and its discounted residual nonpositive strictly above the candidate barrier. This is the sufficient condition required by the existing conditional optimality theorem.
-- source:
--   Original derived specialisation of Loeffen (2008), Theorem 2, proof pp. 6-7, https://arxiv.org/pdf/0811.1862; Avram standing model.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.barrier_generator_nonpositive_of_strict_convex_scale_derivative
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ ⊤ W (Ioi 0))
    (hconv : StrictConvexOn ℝ (Ioi 0) (deriv W)) :
    (0 < X.σ ∨ X.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) ∧
      ∀ x : ℝ, (cstar W).toReal < x →
        X.GeneratorIntegrable (vcstar W) x ∧
        X.generator (vcstar W) x - q * vcstar W x ≤ 0 := by sorry
