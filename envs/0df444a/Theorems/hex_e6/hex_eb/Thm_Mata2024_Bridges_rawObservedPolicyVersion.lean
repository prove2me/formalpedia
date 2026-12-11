-- Prove2me | Theorems.hex_e6.hex_eb.Thm_Mata2024_Bridges_rawObservedPolicyVersion
-- name    : Mata2024.Bridges.rawObservedPolicyVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.343587+00:00
-- url     : https://prove2.me/theorems/e6eb2ae1-f399-5e5c-9a6f-16f3ce68dd16
-- title:
--   Raw Observed Policy Version
-- statement:
--   Raw Observed Policy Version. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawObservedPolicyVersion {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (A : ℝ≥0→Ω→ℝ) (hA : Adapted (S.Fmap i) A)
    (hC : ∀ᵐ ω ∂S.Pmap i, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (O : ℝ≥0×U → ℝ×E) (hO : Measurable O) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ G : (t : ℝ≥0) → (Iic t → ℝ×E) → ℝ,
      (∀ t, Measurable (G t)) ∧
      ∃ V : ℝ≥0×U → ℝ, Measurable V ∧
        (∀ (t : ℝ≥0) (u : U),
          V (t,u) = limUnder atTop (fun n => G (d n (C n t)) (fun s => O (s.val,u)))) ∧
        ∀ᵐ ω ∂S.Pmap i, ∀ u : U, (∀ t, O (t,u) = (S.X t ω,S.H t ω)) →
          ∀ t, V (t,u) = A t ω := by sorry
