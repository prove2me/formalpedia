-- Prove2me | Theorems.hex_fb.hex_ba.Thm_Mata2024_Bridges_rawDyadicPolicyValidity
-- name    : Mata2024.Bridges.rawDyadicPolicyValidity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:00.560844+00:00
-- url     : https://prove2.me/theorems/fbba0008-e6ce-55f8-a7f1-b6ad45fe5e93
-- title:
--   Raw Dyadic Policy Validity
-- statement:
--   Raw Dyadic Policy Validity. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawDyadicPolicyValidity {U : Type} [MeasurableSpace U] (A B X : ℝ≥0→U→ℝ) (x : U→ℝ)
    (hA : ∀ t, Measurable (A t)) (hB : ∀ t, Measurable (B t))
    (hX : ∀ t, Measurable (X t)) (hx : Measurable x) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let e (z : ℕ×ℕ) := d z.1 z.2
    let L (z : ℝ≥0×U) := limUnder atTop (fun n => A (d n (C n z.1)) z.2)
    let R (z : ℝ≥0×U) := limUnder atTop (fun n => B (d n (C n z.1)) z.2)
    let K : Set U := {u |
      (∀ k l, e k ≤ e l → A (e k) u ≤ A (e l) u ∧ B (e k) u ≤ B (e l) u) ∧
        ∀ k, 0 ≤ A (e k) u ∧ 0 ≤ B (e k) u ∧ 0 ≤ x u+X (e k) u-A (e k) u+B (e k) u}
    MeasurableSet K ∧
    ∀ u ∈ K, (∀ t, ContinuousWithinAt (fun s => X s u) (Ici t) t) →
      Monotone (fun t => L (t,u)) ∧ Monotone (fun t => R (t,u)) ∧
      0 ≤ L (0,u) ∧ 0 ≤ R (0,u) ∧
      (∀ t, ContinuousWithinAt (fun s => L (s,u)) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => R (s,u)) (Ici t) t) ∧
      ∀ t, 0 ≤ x u+X t u-L (t,u)+R (t,u) := by sorry
