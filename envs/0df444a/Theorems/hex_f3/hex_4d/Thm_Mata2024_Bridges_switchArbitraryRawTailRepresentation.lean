-- Prove2me | Theorems.hex_f3.hex_4d.Thm_Mata2024_Bridges_switchArbitraryRawTailRepresentation
-- name    : Mata2024.Bridges.switchArbitraryRawTailRepresentation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:20.114454+00:00
-- url     : https://prove2.me/theorems/f34d65ea-ba85-50e6-a991-b25617332e65
-- title:
--   Switch Arbitrary Raw Tail Representation
-- statement:
--   Switch Arbitrary Raw Tail Representation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchArbitraryRawTailRepresentation {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (x : ℝ) (π : Policy Ω) (hp : switchAdmissible S i x π)
    (V : ℝ≥0×U → ℝ×E) (hV : Measurable V) (Ξ₀ Ξ₁ : Ω→U)
    (hVis : ∀ᵐ ω ∂S.Pmap j, ∀ t, V (t,Ξ₀ ω) = (S.X t ω,S.H t ω))
    (hShift : ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V (t,Ξ₁ ω) = (S.X (S.hold 0 ω+t) ω-
        (S.driver (0,i) ω (S.hold 0 ω)+S.mark (0,i,j) ω),S.H (S.hold 0 ω+t) ω))
    (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (hmL : Measurable L) (hmR : Measurable R)
    (hFirst : ∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
      π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) :
    let C := ℝ≥0×(ℝ≥0→ℝ)×ℝ
    let H (ω : Ω) : C := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    ∃ B A : ℝ≥0×(C×U)→ℝ, ∃ y : C→ℝ,
      Measurable B ∧ Measurable A ∧ Measurable y ∧
      (∀ h : C, Adapted (S.Fmap j) (fun t ω => B (t,h,Ξ₀ ω)) ∧
        Adapted (S.Fmap j) (fun t ω => A (t,h,Ξ₀ ω))) ∧
      ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j →
        let T := S.hold 0 ω
        let l := leftLim (fun s : ℝ => π.L s.toNNReal ω) (T:ℝ)
        let r := leftLim (fun s : ℝ => π.R s.toNNReal ω) (T:ℝ)
        y (H ω) = x+S.driver (0,i) ω T+S.mark (0,i,j) ω-l+r ∧
        ∀ t, B (t,H ω,Ξ₁ ω) = π.L (T+t) ω-l ∧
          A (t,H ω,Ξ₁ ω) = π.R (T+t) ω-r := by sorry
