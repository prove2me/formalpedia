-- Prove2me | Theorems.hex_fc.hex_ce.Thm_Mata2024_Bridges_switchRestartWeightedWords
-- name    : Mata2024.Bridges.switchRestartWeightedWords
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:11:33.235947+00:00
-- url     : https://prove2.me/theorems/fcced7ee-9e8a-50c7-944e-bf247aa65c2f
-- title:
--   Factorization of finite restarted chain words and initial holding time
-- statement:
--   Factorization of finite restarted chain words and initial holding time. This uses the exact regime-switching model, including allowed zero-width regimes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchRestartWeightedWords {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (c : ℕ → E) (hc : c 0 = j) (ψ : ℕ → ℝ → ℝ≥0∞) (hψ : ∀ k, Measurable (ψ k))
    (w : ℝ≥0 → ℝ≥0∞) (hw : Measurable w) (n : ℕ) :
    let G (m : ℕ) (ω : Ω) := ∏ k ∈ Finset.range n,
      if S.state (m+k+1) ω = c (k+1) then ψ k (S.hold (m+k) ω : ℝ) else 0
    let B : Set Ω := {ω | S.state 1 ω = j}
    (∫⁻ ω in B,w (S.hold 0 ω)*G 1 ω ∂S.Pmap i) =
      (∫⁻ ω in B,w (S.hold 0 ω) ∂S.Pmap i)*(∫⁻ ω,G 0 ω ∂S.Pmap j) := by sorry
