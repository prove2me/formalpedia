-- Prove2me | Theorems.hex_e0.hex_f7.Thm_Kyprianou_Ch06_WorkerA_bertSelectNegativeCutoffsUniformRetention
-- name    : Kyprianou.Ch06.WorkerA.bertSelectNegativeCutoffsUniformRetention
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:26:07.481942+00:00
-- url     : https://prove2.me/theorems/e0f71206-1ffd-5831-ad88-7b4eed559b4b
-- title:
--   Negative cutoffs uniformly retain half of the capped moment
-- statement:
--   For finite strictly positive capped moments and any positive cutoff sequence tending to zero, one can choose smaller cutoffs tending to zero whose negative capped moments uniformly retain at least half the full value above each positive cutoff.
-- source:
--   Maller (2018), specialised sufficiency finite-cutoff argument.

import Theorems.hex_b3.hex_61.Thm_Kyprianou_Ch06_WorkerA_bertNegativeCutoffRetainsCappedMoment
import Theorems.hex_0a.hex_ed.Thm_Kyprianou_Ch06_WorkerA_bertDiscardedSmallMarkMomentArbitrarilySmall
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertSelectNegativeCutoffsUniformRetention (mu : Measure Real)
    (hfin : ∀ x > 0, (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu) < ⊤)
    (hpos : ∀ x > 0, 0 < (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu))
    (e : Nat → Real) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0)) :
    ∃ d : Nat → Real, (∀ n, 0 < d n ∧ d n ≤ e n) ∧
      Tendsto d atTop (𝓝 0) ∧
      ∀ n x, e n ≤ x →
        (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu).toReal / 2 ≤
          (∫⁻ u in Ici (d n), ENNReal.ofReal (min x u) ∂mu).toReal := by
  sorry
