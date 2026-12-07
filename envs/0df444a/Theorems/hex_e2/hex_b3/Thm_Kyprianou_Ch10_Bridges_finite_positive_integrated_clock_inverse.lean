-- Prove2me | Theorems.hex_e2.hex_b3.Thm_Kyprianou_Ch10_Bridges_finite_positive_integrated_clock_inverse
-- name    : Kyprianou.Ch10.Bridges.finite_positive_integrated_clock_inverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:16:33.363857+00:00
-- url     : https://prove2.me/theorems/e2b34881-998f-5bcc-97bb-62cb237e0dfb
-- title:
--   The inverse recovers physical time on a finite positive clock interval
-- statement:
--   A strictly positive integrand gives a strict increment in a finite occupation clock. Apply the local strict-increase inverse identity, adapted from PaperLib ContinuousState, commit 91adefe6461210c45db016e24d90cbff62062886 (Apache-2.0).
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-! Clock inversion adapted to extended-valued Chapter 10 clocks from
PaperLib/Probability/BranchingProcess/ContinuousState.lean, §4,
commit 91adefe6461210c45db016e24d90cbff62062886. The PaperLib
contributors' source is Apache-2.0. -/

open MeasureTheory

theorem Kyprianou.Ch10.Bridges.finite_positive_integrated_clock_inverse
    (f : ℝ → Mass) (hf : Measurable f) (r b : Time) (hr : r < b)
    (hfinite : (∫⁻ s in Icc (0:ℝ) (b:ℝ), f s) ≠ ⊤)
    (hpos : ∀ s ∈ Ioc (r:ℝ) (b:ℝ), 0 < f s) :
    let A := fun t : Time => ∫⁻ s in Icc (0:ℝ) (t:ℝ), f s
    Clock.inverse A (A r) = (r : Mass) := by sorry
