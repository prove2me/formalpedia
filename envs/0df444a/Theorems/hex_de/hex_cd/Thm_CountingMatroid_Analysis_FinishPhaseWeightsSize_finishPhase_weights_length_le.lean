-- Prove2me | Theorems.hex_de.hex_cd.Thm_CountingMatroid_Analysis_FinishPhaseWeightsSize_finishPhase_weights_length_le
-- name    : CountingMatroid.Analysis.FinishPhaseWeightsSize.finishPhase_weights_length_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-24T13:01:47.9567+00:00
-- url     : https://prove2.me/theorems/decd6c06-c956-4d15-b7ac-1b351181d439
-- title:
--   Phase finishing has bounded rational multiplier growth
-- statement:
--   Let $n\in\mathbb N$, let $s$ be an annealing schedule with observation count $N=s.\mathrm{observations}$ and phase count $L=s.L$, and let $j\in\mathbb N$ be a phase index. Let $w_{ik}\in\mathbb Q$ be multipliers indexed by distinct ordered coordinates $i,k\in[n]$. An observation record contains a paired state, a tape cursor, a natural count $c_\gamma$ for each classifier kind $\gamma$, and a rational numerator sum $u$. Write $c_T$ for its transversal count and $c_{ik}$ for its ordered-defect count. For a rational $a$, define $\operatorname{len}(a)=2+(\operatorname{log2}|\operatorname{num}(a)|+1)+(\operatorname{log2}\operatorname{den}(a)+1)$ using canonical numerator and positive denominator, with $\operatorname{log2}(0)=0$.
--
--   Let $K\in\mathbb N$. Suppose every classifier count satisfies $c_\gamma\le N$, and every input multiplier satisfies $\operatorname{len}(w_{ik})\le K$. If phase finishing succeeds with any ratio $a\in\mathbb Q$ and multiplier table $w'$, then
--
--   $$\operatorname{len}(w'_{ik})\le K+n^2\,4(N+4)\qquad(i\ne k).$$
--
--   This is a bound on the specified rational encoding lengths of successful outputs. It does not assume multiplier positivity or distinctness of writes in the proof.
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/FinishPhaseWeightsSize.lean#L23-L142

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_e9.hex_97.Def_CountingMatroid_Analysis_EstimateMedianResource
import Definitions.hex_66.hex_01.Def_CountingMatroid_Analysis_RationalHeight
import Definitions.hex_4e.hex_02.Def_CountingMatroid_Analysis_ScheduleOpeningCost
import Definitions.hex_86.hex_25.Def_CountingMatroid_Analysis_ScheduleThermalSetupCost
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF

namespace CountingMatroid.Analysis.FinishPhaseWeightsSize
end CountingMatroid.Analysis.FinishPhaseWeightsSize
namespace CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
end CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
namespace CountingMatroid.Analysis.LeastHalvingsCost
end CountingMatroid.Analysis.LeastHalvingsCost
namespace CountingMatroid.Analysis
end CountingMatroid.Analysis
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
set_option autoImplicit false

namespace CountingMatroid.Analysis.FinishPhaseWeightsSize
end CountingMatroid.Analysis.FinishPhaseWeightsSize
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.FinishPhaseWeightsSize
open CountingMatroid.Model CountingMatroid.Model.Operations CountingMatroid.Program
open CountingMatroid.Analysis.ScheduleOtherStepsEnvelope

theorem CountingMatroid.Analysis.FinishPhaseWeightsSize.finishPhase_weights_length_le {n : ℕ} (s : AnnealingSchedule) (j K : ℕ)
    (weights : Multipliers n) (observed : ObservationCursor n)
    (hc : ∀ kind, observed.counts kind ≤ s.observations)
    (hw : ∀ index, binaryRatLength (weights index) ≤ K)
    (ratio : ℚ) (nextWeights : Multipliers n)
    (h : (finishPhase s j weights observed).val = some (ratio, nextWeights)) :
    ∀ index, binaryRatLength (nextWeights index) ≤
      K + n * n * (4 * (s.observations + 4)) := by sorry
