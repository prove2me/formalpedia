-- Prove2me | Theorems.hex_52.hex_f5.Thm_ErdosProblems_Erdos269_restrictedPurePowerCount_eq_restrictedLogFloorSum
-- name    : ErdosProblems.Erdos269.restrictedPurePowerCount_eq_restrictedLogFloorSum
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T19:21:01.512688+00:00
-- url     : https://prove2.me/theorems/52f51035-a956-4d71-a7c1-b3b40292e087
-- title:
--   RestrictedPurePowerCount eq restrictedLogFloorSum
-- statement:
--   For p>1 and positive q,r, the strict smooth count at p^a equals the explicit restricted two-dimensional natural-log floor sum.
-- source:
--   Lean source (Apache-2.0): https://github.com/wcook04/plectis-erdos-lean/blob/cc7e541cf2081c6fef5a5e377d52e365e33b01eb/ErdosProblems/Erdos269/RestrictedFloorSum.lean#L367-L375
--   Related paper by Will Cook (CC-BY-4.0): https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/269/erdos-269-three-prime-running-lcm.tex#L1-L260
--   Paper prior-art bibliography: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/269/erdos-269-three-prime-running-lcm.tex#L681-L689

import Definitions.hex_c6.hex_78.Def_ErdosProblems_Erdos269_ResidueEscape
import Definitions.hex_a7.hex_8a.Def_ErdosProblems_Erdos269_ThreePrimeRunningLcm
import Definitions.hex_d9.hex_16.Def_ErdosProblems_Erdos269_RestrictedFloorSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős #269: restricted floor sums and local windows

Problem-owned landing surface for the exact true-shell floor sums and the
local-window residue reduction.  No declaration here asserts the open
cofinal anti-concentration theorem.
-/


open scoped BigOperators

/-! ## Exact finite strict counts -/

















/-! ## Exact two-dimensional fiber formula -/

open ErdosProblems.Erdos269

theorem ErdosProblems.Erdos269.restrictedPurePowerCount_eq_restrictedLogFloorSum
    (p q r a : ℕ) (hp : 1 < p) (hq : 0 < q) (hr : 0 < r) :
    restrictedPurePowerCount p q r a = restrictedLogFloorSum p q r a := by sorry
