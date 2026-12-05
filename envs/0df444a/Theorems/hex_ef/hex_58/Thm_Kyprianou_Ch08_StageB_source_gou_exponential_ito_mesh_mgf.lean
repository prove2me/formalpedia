-- Prove2me | Theorems.hex_ef.hex_58.Thm_Kyprianou_Ch08_StageB_source_gou_exponential_ito_mesh_mgf
-- name    : Kyprianou.Ch08.StageB.source_gou_exponential_ito_mesh_mgf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:15:07.887644+00:00
-- url     : https://prove2.me/theorems/ef58a0b9-854c-50ef-8f58-dc2d3a0b2dbd
-- title:
--   Exponential moment of the exact generalized OU Ito mesh
-- statement:
--   For each finite mesh of the generalized OU stochastic integral, the normalized exponential moment is integrable and equals the exponential of the corresponding left Riemann sum of the driver Laplace exponent.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch08
open scoped NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_exponential_ito_mesh_mgf (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (r v : ℝ) (hv : 0 ≤ v) (t : ℝ≥0) (n : ℕ) :
    let Z w := v*Real.exp (-r*(t:ℝ))*gouItoApprox D.X r n t w
    let R := ∑ k ∈ Finset.range (n+1), ((t:ℝ)/((n:ℝ)+1)) *
      ψ (v * Real.exp (-r*((t:ℝ)-(t:ℝ)*((k:ℝ)/((n:ℝ)+1)))))
    Integrable (fun w => Real.exp (Z w)) P ∧
      (∫ w, Real.exp (Z w) ∂P) = Real.exp R := by sorry
