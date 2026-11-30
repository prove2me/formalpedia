-- Prove2me | Theorems.hex_dc.hex_c5.Thm_Kyprianou_Ch06_WorkerC_markedClockStieltjesSupport
-- name    : Kyprianou.Ch06.WorkerC.markedClockStieltjesSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:18:55.39361+00:00
-- url     : https://prove2.me/theorems/dcc5aa98-f333-55c7-b5dd-e47072d02ae1
-- title:
--   Stieltjes support of a locally finite positive marked clock
-- statement:
--   The Stieltjes measure of a locally finite marked clock with strictly positive marks, including its initial atom, has support exactly the closure of the contact times and zero.
-- source:
--   Kyprianou (2006), Definition 6.1 and Theorem 6.7(ii).

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.markedClockStieltjesSupport (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal) (hM : ∀ i, 0 < M i)
    (L : NNReal → NNReal)
    (hL : ∀ t, L t = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard + 1), M i)
    (hm : Monotone L)
    (hr : ∀ t, ContinuousWithinAt L (Ici t) t) :
    ∃ f : StieltjesFunction NNReal, (∀ t, f t = (L t : Real)) ∧
      (f.measure + ENNReal.ofReal (L 0 : Real) • Measure.dirac 0).support =
        closure (insert 0 (C ∩ Ioi 0)) := by
  sorry
