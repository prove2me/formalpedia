-- Prove2me | Theorems.hex_f5.hex_c8.Thm_Kyprianou_Ch08_StageB_esscher_discount_coefficient_right_limit
-- name    : Kyprianou.Ch08.StageB.esscher_discount_coefficient_right_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:55:07.198752+00:00
-- url     : https://prove2.me/theorems/f5c81421-9717-57dc-a876-c767c1e54503
-- title:
--   Right-limit Esscher coefficient at every discount
-- statement:
--   The noncritical explicit fraction tends to the selected Esscher coefficient, whose defining limit exists whenever the exponent equals the discount.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_ab.hex_fc.Thm_Kyprianou_Ch08_StageB_sourceCriticalEsscherSlope
import Theorems.hex_e5.hex_1b.Thm_Kyprianou_Ch08_StageB_esscher_right_root_coefficient_limit
import Theorems.hex_9f.hex_2d.Thm_Kyprianou_Ch08_StageB_largest_root_discount_right_continuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- The selected Esscher coefficient is the right limit of the noncritical
    ratio, including a zero-discount root that is not the largest root. -/

theorem Kyprianou.Ch08.StageB.esscher_discount_coefficient_right_limit (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (p c : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun h : ℝ => (h+p-ψ c)/(Phi ψ (h+p)-c)) (𝓝[>] (0 : ℝ))
      (𝓝 (esscherDownCoefficient ψ c p)) ∧
    (p = ψ c → HasEsscherCoefficientLimit ψ c) := by sorry
