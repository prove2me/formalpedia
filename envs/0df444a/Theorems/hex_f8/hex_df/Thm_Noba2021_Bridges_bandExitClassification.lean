-- Prove2me | Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
-- name    : Noba2021.Bridges.bandExitClassification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:54:32.579842+00:00
-- url     : https://prove2.me/theorems/f8dff0dd-1e96-5425-86a0-e5e2a4ce35c1
-- title:
--   The first strict band exit has one finite contact side
-- statement:
--   The two finite candidate times cannot coincide for a positive-width band.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.bandExitClassification (Y : ℝ≥0 → ℝ) (a : ℝ) (ha : 0 < a) (h0 : Y 0 ∈ Icc 0 a)
    (hR : ∀ t, ContinuousWithinAt Y (Ici t) t) :
    let U := firstAbove (fun t (_ : Unit) => Y t) a ()
    let D := firstBelow (fun t (_ : Unit) => Y t) 0 ()
    (∀ s : ℝ≥0, (s:WithTop ℝ≥0) < U → (s:WithTop ℝ≥0) < D → Y s ∈ Icc 0 a) ∧
    (∀ s : ℝ≥0, U = (s:WithTop ℝ≥0) → a ≤ Y s) ∧
    (∀ s : ℝ≥0, D = (s:WithTop ℝ≥0) → Y s ≤ 0) ∧
    (U = ⊤ ∧ D = ⊤ ∨
      (∃ s : ℝ≥0, U = (s:WithTop ℝ≥0) ∧ U < D) ∨
      (∃ s : ℝ≥0, D = (s:WithTop ℝ≥0) ∧ D < U)) := by sorry
