-- Prove2me | Theorems.hex_dd.hex_34.Thm_CountingMatroid_Analysis_EmpiricalPhaseCertificate_raw_phase_certified
-- name    : CountingMatroid.Analysis.EmpiricalPhaseCertificate.raw_phase_certified
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-24T14:16:32.627518+00:00
-- url     : https://prove2.me/theorems/dd34dadf-5db4-4154-9d00-aefeecfc7c5d
-- title:
--   Raw empirical phase estimates imply the operational phase certificate
-- statement:
--   Let $n,r\in\mathbb N$ and let $o_1,o_2$ be Boolean subset oracles on an $n$-element set. Fix a tape $t:\mathbb N\to\{0,1\}$, an annealing schedule $s$, and a phase index $j\in\mathbb N$, with $0\le\eta=s.\eta\le1/3$. Index defect classes by ordered distinct pairs $\alpha=(e,f)$, with pair $e$ empty and pair $f$ full. All other pairs are singly occupied. For a paired state $S$, let $\mathsf r(S)$ be its operational paired-rank value; the unmultiplied weight at parameter $q_a$ is $q_a^{\max(n-\mathsf r(S),0)}$. Let $C_a$ be the transversal partition sum at $q_a=s.\rho^a$, let $D_a(\alpha)$ be the corresponding unmultiplied defect partition sum, and set $$I_a(\alpha)=C_a/D_a(\alpha),\qquad R_j=C_{j+1}/C_j.$$ Assume the actual phase history reaches a cursor $c$, its restart succeeds at a state/tape pair, and its observation phase succeeds with counts $c_0,c_\alpha$ and numerator $U$. Assume $c$ has factor-four good multipliers: current weights approximate $I_j$, and stored tables at each level $a\le j$ approximate $I_a$, between one quarter and four times those values.
--
--   Suppose also that $N=s.\mathrm{observations}>0$ and there exist $p_0>0,p_\alpha>0$ with $R_j>0$, positive current multipliers $w_\alpha$, $$I_j(\alpha)=w_\alpha p_0/p_\alpha,\qquad I_j(\alpha)/2\le I_{j+1}(\alpha)\le2I_j(\alpha),$$ and relative error at most $\eta$ for $c_0/N$, $U/N$, and $c_\alpha/N$ against $p_0$, $p_0R_j$, and $p_\alpha$, respectively. Then phase $j$ is certified: its actual transition reaches a cursor $c'$ and a ratio $\widehat R$ with $$c'.\mathrm{product}=c.\mathrm{product}\,\widehat R,\qquad\frac{1-\eta}{1+\eta}\le\frac{\widehat R}{R_j}\le\frac{1+\eta}{1-\eta},$$ retaining the input good-multiplier guarantees and establishing them at level $j+1$ whenever $j+1<s.L$. This connects raw observations to the exact executed update.
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/EmpiricalPhaseCertificate.lean#L123-L161

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_5e.hex_97.Def_CountingMatroid_Analysis_EmpiricalPhaseCertificate
import Definitions.hex_e9.hex_97.Def_CountingMatroid_Analysis_EstimateMedianResource
import Definitions.hex_da.hex_a5.Def_CountingMatroid_Analysis_FinishPhaseEmpiricalUpdate
import Definitions.hex_73.hex_0c.Def_CountingMatroid_Analysis_FirstPhaseFailure
import Definitions.hex_b9.hex_5e.Def_CountingMatroid_Analysis_PhaseResourcePrimitives
import Definitions.hex_66.hex_01.Def_CountingMatroid_Analysis_RationalHeight
import Definitions.hex_c6.hex_51.Def_CountingMatroid_Analysis_RelativeObservationBounds
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_4e.hex_02.Def_CountingMatroid_Analysis_ScheduleOpeningCost
import Definitions.hex_86.hex_25.Def_CountingMatroid_Analysis_ScheduleThermalSetupCost
import Definitions.hex_b3.hex_3d.Def_CountingMatroid_Analysis_TransversalPartition
import Definitions.hex_80.hex_b6.Def_CountingMatroid_Analysis_TransversalProjection
import Definitions.hex_b8.hex_6f.Def_CountingMatroid_Interface_Pseudocode
import Definitions.hex_a5.hex_3f.Def_CountingMatroid_Interface_Pseudocode_Extension1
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
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF

namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
namespace CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
end CountingMatroid.Analysis.ScheduleOtherStepsEnvelope
namespace CountingMatroid.Analysis.LeastHalvingsCost
end CountingMatroid.Analysis.LeastHalvingsCost
namespace CountingMatroid.Analysis
end CountingMatroid.Analysis
namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
set_option autoImplicit false

namespace CountingMatroid.Analysis.EmpiricalPhaseCertificate
end CountingMatroid.Analysis.EmpiricalPhaseCertificate
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.EmpiricalPhaseCertificate

open CountingMatroid.Model CountingMatroid.Model.Operations CountingMatroid.Program
open CountingMatroid.Analysis.RelativeObservationBounds
open CountingMatroid.Analysis.FinishPhaseEmpiricalUpdate

theorem CountingMatroid.Analysis.EmpiricalPhaseCertificate.raw_phase_certified {n : ℕ} (r : ℕ) (o₁ o₂ : IndependenceOracle n)
    (tape : ℕ → Bool) (s : AnnealingSchedule) (j : ℕ)
    (hη : 0 ≤ s.η) (hηsmall : s.η ≤ 1 / 3)
    (hraw : RawPhaseEstimates r o₁ o₂ tape s j) :
    FirstPhaseFailure.CertifiedPhase r o₁ o₂ tape s j := by sorry
