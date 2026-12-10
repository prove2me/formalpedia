-- Prove2me | Theorems.hex_ec.hex_bf.Thm_Mata2024_Bridges_switchPathSegmentEnvelope
-- name    : Mata2024.Bridges.switchPathSegmentEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:42:02.860347+00:00
-- url     : https://prove2.me/theorems/ecbfd284-70d0-56c6-bb14-931529e41b13
-- title:
--   Segmentwise path maximum envelope
-- statement:
--   The supremum of the concatenated driver is bounded by the sum of the segment maxima and transition-mark bounds.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchPathSegmentEnvelope {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∀ᵐ ω ∂S.Pmap i, ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n) →
      (∀ n t, t ≤ S.hold n ω → |S.driver (n,S.state n ω) ω t| ≤ b n) →
      (∀ n, |S.driver (n,S.state n ω) ω (S.hold n ω)|+
        |S.mark (n,S.state n ω,S.state (n+1) ω) ω| ≤ b n) →
      ∀ t u, u ≤ t → |S.X u ω| ≤ ∑ n ∈ Finset.range (segmentIndex S t ω+1), b n := by sorry
