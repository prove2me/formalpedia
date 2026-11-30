-- Prove2me | Theorems.hex_ea.hex_ca.Thm_Kyprianou_Ch06_WorkerC2_strictContactAttainmentFromRationalDelays
-- name    : Kyprianou.Ch06.WorkerC2.strictContactAttainmentFromRationalDelays
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:29:27.416442+00:00
-- url     : https://prove2.me/theorems/eaca9a13-24b5-5cd5-a92c-d58ba44572a2
-- title:
--   Attainment of a finite strict contact infimum separated from its starting time
-- statement:
--   If the finite weak delayed contact infima at all nonnegative rational delays are attained, then the finite strict contact infimum following any earlier time is attained whenever it is strictly separated from that earlier time.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii).

import Theorems.hex_d3.hex_42.Thm_Kyprianou_Ch06_WorkerC1_strictContactInfimumFromWeakRationalInfima
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Mathlib.Data.ENNReal.Operations
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.strictContactAttainmentFromRationalDelays (C : Set NNReal)
    (hAtt : ∀ q : ℚ≥0,
      let D : WithTop NNReal := sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | (q : NNReal) ≤ r ∧ r ∈ C})
      D ≠ ⊤ → D.untopD 0 ∈ C)
    (a : WithTop NNReal) :
    let T : WithTop NNReal := sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | a < (r : WithTop NNReal) ∧ r ∈ C})
    a < T → T ≠ ⊤ → T.untopD 0 ∈ C := by
  sorry
