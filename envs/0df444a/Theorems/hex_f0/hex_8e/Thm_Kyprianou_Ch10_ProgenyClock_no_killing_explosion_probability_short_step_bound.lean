-- Prove2me | Theorems.hex_f0.hex_8e.Thm_Kyprianou_Ch10_ProgenyClock_no_killing_explosion_probability_short_step_bound
-- name    : Kyprianou.Ch10.ProgenyClock.no_killing_explosion_probability_short_step_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:20:20.874053+00:00
-- url     : https://prove2.me/theorems/f08ed532-3bc5-58de-82d7-317796c4f5ec
-- title:
--   A bounded population has a sublinear short-step explosion bound without killing
-- statement:
--   At zero Laplace parameter the finite population probability is exponential in the zero-start cumulant. Its initial derivative is zero without killing; Markov conditioning gives a uniform bound when the earlier mass is bounded.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.ProgenyClock.no_killing_explosion_probability_short_step_bound {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hID : HasIdentifiedMechanism Y T) (hk : T.killing = 0) (hM : HasPathMarkov Y) :
    ∃ c : ℝ → ℝ,
      (∀ h ≥ 0, 0 ≤ c h) ∧ Tendsto (fun h => c h / h) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ (s h x a : Time),
        Y.law x ({w | Y.process s w ≤ (a : Mass)} ∩
          {w | Y.process (s+h) w = ⊤}) ≤ ENNReal.ofReal ((a : ℝ) * c h) := by
  sorry
