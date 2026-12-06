-- Prove2me | Theorems.hex_e3.hex_05.Thm_Kyprianou_Ch09_B1_sourceFirstDrawdownContactBVV1
-- name    : Kyprianou.Ch09.B1.sourceFirstDrawdownContactBVV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:21:38.967789+00:00
-- url     : https://prove2.me/theorems/e305d753-a73c-53a7-bce3-8f6390c4b73c
-- title:
--   Contact of the actual first strict drawdown
-- statement:
--   Continuity of the running maximum and right continuity of the path imply that the finite first strict drawdown attains at least the threshold.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_12.hex_94.Thm_Kyprianou_Ch09_B1_sourceStrictClockContactV1
import Theorems.hex_4e.hex_db.Thm_Kyprianou_Ch09_B1_sourceRunningMaximumLipschitzV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- A finite source strict drawdown clock reaches at least the target
drawdown. The running maximum is continuous because the subordinator
cannot increase the upward speed of the original path. -/

theorem Kyprianou.Ch09.B1.sourceFirstDrawdownContactBVV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (x z : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hFin : ∀ᵐ w ∂P, firstStrictReflectedAbove X x z w ≠ ⊤) :
    let τ := firstStrictReflectedAbove X x z
    ∀ᵐ w ∂P, z ≤ max x (pathSupAt X (τ w) w) - X ((τ w).untopD 0) w := by sorry
