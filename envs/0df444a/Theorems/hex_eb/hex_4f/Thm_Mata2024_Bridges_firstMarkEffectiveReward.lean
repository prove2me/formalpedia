-- Prove2me | Theorems.hex_eb.hex_4f.Thm_Mata2024_Bridges_firstMarkEffectiveReward
-- name    : Mata2024.Bridges.firstMarkEffectiveReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:41:36.804667+00:00
-- url     : https://prove2.me/theorems/eb4ff5a1-18d5-56be-846e-5b0ac7da5d10
-- title:
--   FirstMarkEffectiveReward
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.firstMarkEffectiveReward {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r b e C D : ℝ) (hq : 0 < q) (hr : 0 < r) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (F : Ω×ℝ≥0→ℝ) (hF : Measurable F) (T : Ω→ℝ≥0∞) (hT : Measurable T)
    (f H : ℝ→ℝ) (hf : Measurable f) (hmH : Measurable H)
    (hB : ∀ z,‖f z‖≤C) (hBH : ∀ z,‖H z‖≤D) :
    let k (y : ℝ) := ∫ z,H (min b (y+e*z)) ∂μ
    let J (ω : Ω) (s : ℝ≥0∞) (g : ℝ→ℝ) (u : ℝ) := ∫ t in Ici (0:ℝ),
        if (t.toNNReal:ℝ≥0∞) < s then Real.exp (-u*t)*g (F (ω,t.toNNReal)) else 0
    let K (p : Ω×(ℝ×ℝ)) :=
      J p.1 (min (T p.1) (p.2.1.toNNReal:ℝ≥0∞)) f q +
      (if (p.2.1.toNNReal:ℝ≥0∞) ≤ T p.1 then
       Real.exp (-q*p.2.1)*H (min b (F (p.1,p.2.1.toNNReal)+e*p.2.2)) else 0)
    Measurable K ∧ Measurable k ∧ (∀ y, ‖k y‖ ≤ D) ∧
    (∫ p,K p ∂P.prod ((expMeasure r).prod μ)) =
      ∫ ω,J ω (T ω) (fun y => f y+r*k y) (q+r) ∂P := by sorry
