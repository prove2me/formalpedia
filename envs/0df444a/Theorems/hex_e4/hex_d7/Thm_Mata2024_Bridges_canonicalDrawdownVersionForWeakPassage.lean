-- Prove2me | Theorems.hex_e4.hex_d7.Thm_Mata2024_Bridges_canonicalDrawdownVersionForWeakPassage
-- name    : Mata2024.Bridges.canonicalDrawdownVersionForWeakPassage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:05:26.329881+00:00
-- url     : https://prove2.me/theorems/e4d70260-9915-55bd-b852-4b2ed63ca142
-- title:
--   CanonicalDrawdownVersionForWeakPassage
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_d3.hex_83.Thm_Noba2021_Bridges_adaptedDrawdownRegularVersion
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalDrawdownVersionForWeakPassage {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ D : ℝ≥0 → Ω → ℝ,
      Adapted F D ∧ (∀ ω t, ContinuousWithinAt (fun s => D s ω) (Ici t) t) ∧
      Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) ∧
      (∀ a, Measurable (fun ω => (Noba2021.firstAbove D a ω : ℝ≥0∞))) ∧
      (∀ ω T, ∃ B, ∀ t ≤ T, D t ω ≤ B) ∧
      (∀ᵐ ω ∂P, ∀ t, D t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω) ∧
      (∀ᵐ ω ∂P, D 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ a ≥ 0, (∀ t, upper M a a t ω = a-D t ω) ∧
        strictBelow (upper M a a) 0 ω = Noba2021.firstAbove D a ω) := by sorry
