-- Prove2me | solution 1 for ErdosProblems.Erdos269.PaperR10.running_lcm_real_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T22:25:39.042519+00:00
-- url     : https://prove2.me/submissions/9f5687f5-c8e6-4920-895f-6e10cf42b03b

import Definitions.hex_0f.hex_6b.Def_ErdosProblems_Erdos269_BoundedRadixTailEscape
import Definitions.hex_c6.hex_78.Def_ErdosProblems_Erdos269_ResidueEscape
import Definitions.hex_a7.hex_8a.Def_ErdosProblems_Erdos269_ThreePrimeRunningLcm
import Definitions.hex_d9.hex_16.Def_ErdosProblems_Erdos269_RestrictedFloorSum
import Definitions.hex_df.hex_f9.Def_ErdosProblems_Erdos269_DyadicBlockMassIdentity
import Definitions.hex_9f.hex_10.Def_ErdosProblems_Erdos269_DyadicBlockThresholdPartition
import Definitions.hex_c3.hex_f4.Def_ErdosProblems_Erdos269_DyadicOrderedTailRecurrence
import Definitions.hex_a8.hex_a1.Def_ErdosProblems_Erdos269_DyadicShellSummability
import Definitions.hex_62.hex_7a.Def_ErdosProblems_Erdos269_IntegralBranchExtinction
import Definitions.hex_b0.hex_ec.Def_ErdosProblems_Shared_IrrationalRotationStaircase
import Definitions.hex_90.hex_61.Def_ErdosProblems_Erdos269_KernelCarryRank
import Definitions.hex_19.hex_32.Def_ErdosProblems_Erdos269_RealCutoffR10
import Theorems.hex_d1.hex_b9.Thm_ErdosProblems_Erdos269_smoothPrefixLcm_eq_threePrimeHeight
import Theorems.hex_a7.hex_8c.Thm_ErdosProblems_Erdos269_PaperR10_realPrefixExponents_eq
import Theorems.hex_5d.hex_94.Thm_ErdosProblems_Erdos269_PaperR10_realThreePrimeHeight_eq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Real.Archimedean
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

                                                                               
                                                                                
                                                                         
                                        

namespace ErdosProblems.Erdos269.PaperR10
open scoped BigOperators
end ErdosProblems.Erdos269.PaperR10

open scoped BigOperators
open ErdosProblems in
open ErdosProblems.Erdos269 in
open ErdosProblems.Erdos269.PaperR10 in
theorem solution {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {x : ℝ} (hx : 1 ≤ x) :
    realPrefixLcm p q r x = realThreePrimeHeight p q r x := by
  have hn : ⌊x⌋₊ ≠ 0 := by have h := (Nat.one_le_floor_iff x).mpr hx; omega
  rw [realThreePrimeHeight_eq hp.one_lt hq.one_lt hr.one_lt hx]
  unfold realPrefixLcm
  rw [realPrefixExponents_eq hp.one_lt hq.one_lt hr.one_lt hx]
  exact smoothPrefixLcm_eq_threePrimeHeight hp hq hr hpq hpr hqr hn
