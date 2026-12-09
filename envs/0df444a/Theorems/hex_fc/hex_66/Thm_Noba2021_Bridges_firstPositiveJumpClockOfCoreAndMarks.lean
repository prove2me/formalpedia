-- Prove2me | Theorems.hex_fc.hex_66.Thm_Noba2021_Bridges_firstPositiveJumpClockOfCoreAndMarks
-- name    : Noba2021.Bridges.firstPositiveJumpClockOfCoreAndMarks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:34:52.099185+00:00
-- url     : https://prove2.me/theorems/fc663e9c-347d-51b1-84e2-a5e259fa1780
-- title:
--   The first positive jump of the core plus marks is the first marked time
-- statement:
--   No positive jump can occur while the jump component is zero, and continuity of the negative core at the first positive mark prevents cancellation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.firstPositiveJumpClockOfCoreAndMarks (Y J : ℝ≥0 → ℝ) (s : ℝ≥0) (hs : 0<s) (hY : IsCadlag Y)
    (hBefore : ∀ t<s,J t=0) (hMark : 0<J s)
    (hNo : ∀ t l : ℝ, 0<t → Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal) (𝓝[<] t) (𝓝 l) →
      Y t.toNNReal≤l)
    (hAt : Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y s))) :
    let V (t : ℝ) := if t<0 then 0 else Y t.toNNReal + J t.toNNReal
    sInf ((fun t : ℝ => (t.toNNReal:ℝ≥0∞)) ''
      {t : ℝ | 0<t ∧ Function.leftLim V t < V t})=(s:ℝ≥0∞) := by sorry
