-- Prove2me | Theorems.hex_fe.hex_65.Thm_Mata2024_Bridges_signedCoreAndMarkPaths
-- name    : Mata2024.Bridges.signedCoreAndMarkPaths
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:43:37.431265+00:00
-- url     : https://prove2.me/theorems/fe65d238-bb7e-59a4-937f-65ee9495daab
-- title:
--   SignedCoreAndMarkPaths
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.signedCoreAndMarkPaths (Y J : ℝ≥0→ℝ) (s : ℝ≥0) (hs : 0 < s) (hY : IsCadlag Y)
    (hX : IsCadlag (fun t => Y t+J t)) (hBefore : ∀ t < s,J t=0) (hMark : 0 < J s)
    (hNo : ∀ t l : ℝ, 0 < t →
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y u.toNNReal) (𝓝[<] t) (𝓝 l) →
      Y t.toNNReal ≤ l)
    (hAt : Tendsto (fun u : ℝ => if u < 0 then 0 else Y u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y s)))
    (e : ℝ) (he : e*e=1) :
    let U (t : ℝ≥0) := e*Y t
    let V (t : ℝ≥0) := e*(Y t+J t)
    let W (t : ℝ) := if t < 0 then 0 else e*V t.toNNReal
    IsCadlag U ∧ IsCadlag V ∧ IsCadlag (fun t => e*V t) ∧ ContinuousWithinAt U (Iio s) s ∧
    (∀ t < s,V t=U t) ∧ V s=U s+e*J s ∧
    sInf ((fun t : ℝ => (t.toNNReal:ℝ≥0∞)) '' {t : ℝ | 0 < t ∧ Function.leftLim W t < W t}) =
      (s:ℝ≥0∞) := by sorry
