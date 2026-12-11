-- Prove2me | Theorems.hex_f4.hex_8a.Thm_Mata2024_Bridges_equalMeshNegativeGridCoverage
-- name    : Mata2024.Bridges.equalMeshNegativeGridCoverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:23:00.44951+00:00
-- url     : https://prove2.me/theorems/f48a54d3-89c1-5679-9f5a-35b65ccfd4f8
-- title:
--   Equal Mesh Negative Grid Coverage
-- statement:
--   Equal Mesh Negative Grid Coverage. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.equalMeshNegativeGridCoverage {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hReg : ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0)
    (T : ℝ≥0) (hT : 0 < T) :
    let B (m : ℕ) : Set Ω := {ω | ∃ k : Fin (2^m+1),
      M.X ((k.val:ℝ≥0)*(T/(2:ℝ≥0)^m)) ω < 0}
    (∀ m, MeasurableSet (B m)) ∧ Monotone B ∧ (⨆ m,P (B m)) = 1 := by sorry
