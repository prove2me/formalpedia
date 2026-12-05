-- Prove2me | Theorems.hex_db.hex_a3.Thm_Kyprianou_Ch08_StageB_source_halfline_exponential_occupation
-- name    : Kyprianou.Ch08.StageB.source_halfline_exponential_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:51:42.656947+00:00
-- url     : https://prove2.me/theorems/dba3d988-46ad-5df9-bb02-57001db3df42
-- title:
--   Exponential occupation on the source half line
-- statement:
--   The killed positive-halfline occupation of the actual source process, exponentially weighted in space below the root, equals the explicit scale tail and compact convolution.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_f0.hex_8c.Thm_Kyprianou_Ch08_StageB_nonnegative_killed_occupation_real_integrable_sections
import Theorems.hex_4c.hex_c4.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2
import Theorems.hex_e4.hex_7f.Thm_Kyprianou_Ch08_StageB_tiltedScale_monotone_of_excursionRepresentationV1
import Theorems.hex_c6.hex_e6.Thm_Kyprianou_Ch08_StageB_killed_halfline_density_exponential_integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_halfline_exponential_occupation (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q θ r : ℝ) (hq : 0 ≤ q) (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hθΦ : θ < Phi ψ q) :
    let τ := fun w => tauMinus (shifted D.X r) 0 w
    let f := fun s : ℝ =>
      ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w},
        Real.exp (-q * (s.toNNReal : ℝ) + θ * (r + D.X s.toNNReal w)) ∂P
    IntegrableOn f (Ioi (0 : ℝ)) volume ∧
      (∫ s in Ioi (0 : ℝ), f s) =
        W q r / (Phi ψ q-θ) -
          Real.exp (θ*r) * ∫ y in (0 : ℝ)..r, Real.exp (-θ*y)*W q y := by sorry
