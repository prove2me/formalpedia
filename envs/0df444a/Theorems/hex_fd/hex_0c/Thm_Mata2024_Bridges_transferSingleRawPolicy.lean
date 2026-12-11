-- Prove2me | Theorems.hex_fd.hex_0c.Thm_Mata2024_Bridges_transferSingleRawPolicy
-- name    : Mata2024.Bridges.transferSingleRawPolicy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:54.849919+00:00
-- url     : https://prove2.me/theorems/fd0cb340-2b47-5312-a37b-b94cca5cc091
-- title:
--   Transfer Single Raw Policy
-- statement:
--   Transfer Single Raw Policy. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.transferSingleRawPolicy {Ω : Type} [mΩ : MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (ρ : Policy Ω) (x q : ℝ) (hρ : Admissible M q x ρ)
    (Y : Ω→ℝ≥0→ℝ) (hmY : Measurable Y)
    (hY : Q.map Y = P.map (fun ω s => M.X s ω))
    (hCd : ∀ᵐ ω ∂Q, ∀ t, ContinuousWithinAt (Y ω) (Ici t) t) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ (g h : (t : ℝ≥0)→(Iic t→ℝ)→ℝ) (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ),
      (∀ t, Measurable (g t)) ∧ (∀ t, Measurable (h t)) ∧ Measurable L ∧ Measurable R ∧
      (∀ t W, L (t,W) = limUnder atTop (fun n => g (d n (C n t)) (fun s => W s.val))) ∧
      (∀ t W, R (t,W) = limUnder atTop (fun n => h (d n (C n t)) (fun s => W s.val))) ∧
      (∀ᵐ ω ∂P, ∀ t, L (t,fun s => M.X s ω) = ρ.L t ω ∧ R (t,fun s => M.X s ω) = ρ.R t ω) ∧
      ∀ᵐ ω ∂Q, Monotone (fun t => L (t,Y ω)) ∧ Monotone (fun t => R (t,Y ω)) ∧
        0 ≤ L (0,Y ω) ∧ 0 ≤ R (0,Y ω) ∧
        (∀ t,ContinuousWithinAt (fun s => L (s,Y ω)) (Ici t) t) ∧
        (∀ t,ContinuousWithinAt (fun s => R (s,Y ω)) (Ici t) t) ∧
        ∀ t, 0 ≤ x+Y ω t-L (t,Y ω)+R (t,Y ω) := by sorry
