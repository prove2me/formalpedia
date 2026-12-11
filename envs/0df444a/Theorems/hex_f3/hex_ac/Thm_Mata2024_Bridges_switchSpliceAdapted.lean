-- Prove2me | Theorems.hex_f3.hex_ac.Thm_Mata2024_Bridges_switchSpliceAdapted
-- name    : Mata2024.Bridges.switchSpliceAdapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:28.40073+00:00
-- url     : https://prove2.me/theorems/f3ac26b0-3ef9-543c-b16a-5924affebd19
-- title:
--   Switch Splice Adapted
-- statement:
--   Switch Splice Adapted. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchSpliceAdapted {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (V : E→ℝ≥0×U→ℝ×E) (hmV : ∀ j, Measurable (V j)) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hShift : ∀ j, ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V j (t,Ξ ω) = (S.X (S.hold 0 ω+t) ω-S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω))
    (O : ℝ≥0→Ω→ℝ) (hmO : Adapted (S.Fmap i) O)
    (l y : Ω→ℝ)
    (hHead : Adapted (S.Fmap i) (fun t ω => if S.hold 0 ω ≤ t then (l ω,y ω,S.state 1 ω) else (0,0,i)))
    (K : E→ℝ→ℕ) (hmK : ∀ j, Measurable (K j))
    (c : E→ℝ→ℝ) (hmC : ∀ j, Measurable (c j))
    (G : E→ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ) (hmG : ∀ j k t, Measurable (G j k t))
    (A : E→ℕ→ℝ≥0×U→ℝ) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    (∀ j k t u, A j k (t,u) = limUnder atTop (fun n =>
        G j k (d n (C n t)) (fun s => V j (s.val,u)))) →
    Adapted (S.Fmap i) (fun t ω =>
      if t < S.hold 0 ω then O t ω else
        l ω + A (S.state 1 ω) (K (S.state 1 ω) (y ω)) (t-S.hold 0 ω,Ξ ω) + c (S.state 1 ω) (y ω)) := by sorry
