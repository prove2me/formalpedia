-- Prove2me | Theorems.hex_e9.hex_70.Thm_CountingMatroid_Analysis_ChainStepIntervalReplay_chainStep_success_interval
-- name    : CountingMatroid.Analysis.ChainStepIntervalReplay.chainStep_success_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-24T15:36:48.361331+00:00
-- url     : https://prove2.me/theorems/e970030d-2f78-4afc-946c-f91abc728a5b
-- title:
--   Successful chain steps replay their consumed tape interval
-- statement:
--   Let $n,r\in\mathbb N$, let $o_1,o_2:\{0,1\}^n\to\{0,1\}$ be fixed Boolean oracle functions, let $q\in\mathbb Q$, and let $w$ assign a rational multiplier to every ordered pair of distinct indices in $[n]=\{0,\ldots,n-1\}$. Paired states are subsets of $[n]\times\{0,1\}$. A state is classifier-valid when it is either a transversal (one element from every pair) or has exactly one empty pair and one distinct full pair, with one element from every other pair.
--
--   Fix a rejection-trial cap $T\in\mathbb N$, a paired state $X$, and starting position $c\in\mathbb N$. Let $F(\omega)$ be the optional state-cursor value returned by the chain step using the Boolean tape $\omega:\mathbb N\to\{0,1\}$. If $F(\omega)=\operatorname{some}(Y,b)$, then
--
--   $$c\le b,\qquad \omega'|_{[c,b)}=\omega|_{[c,b)}\ \Longrightarrow\ F(\omega')=\operatorname{some}(Y,b).$$
--
--   Thus every successful chain transition is determined by exactly the tape interval up to its returned cursor; no validity or positivity hypothesis is needed.
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/ChainStepIntervalReplay.lean#L77-L208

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
import Definitions.hex_00.hex_ef.Def_CountingMatroid_Analysis_BoundedUniformReplay
import Definitions.hex_17.hex_cf.Def_CountingMatroid_Analysis_ChainStepIntervalReplay
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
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
set_option autoImplicit false

/-!
Success-path replay for the charged chain step. A successful transition has
a monotone cursor and depends only on its consumed bit interval. The generic
option-fold lemma also retains the program's absorbing abort state.
-/

namespace CountingMatroid.Analysis.ChainStepIntervalReplay
end CountingMatroid.Analysis.ChainStepIntervalReplay
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.ChainStepIntervalReplay
open CountingMatroid.Model CountingMatroid.Model.Operations CountingMatroid.Program
open CountingMatroid.Analysis.BoundedUniformReplay

theorem CountingMatroid.Analysis.ChainStepIntervalReplay.chainStep_success_interval {n : ℕ} (r : ℕ)
    (o₁ o₂ : IndependenceOracle n) (trials : ℕ) (q : ℚ)
    (weights : Multipliers n) (state : PairedSet n) (start : ℕ) :
    SuccessReplay (fun tape => (chainStep r o₁ o₂ tape trials q weights state start).val)
      Prod.snd start := by sorry
