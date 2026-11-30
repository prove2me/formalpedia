-- Prove2me | Theorems.hex_e7.hex_8c.Thm_Lax689794Proofs_Fun_E3B_wtopPlans_runs
-- name    : Lax689794Proofs.Fun.E3B.wtopPlans_runs
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:11:22.193226+00:00
-- url     : https://prove2.me/theorems/e78cd63a-e850-5e18-ad9b-efe24e5c4634
-- title:
--   Output-sensitive execution of top introduce-plan enumeration
-- statement:
--   For a characteristic node $t$ and a vertex $v$, let $U$ bound the node size, maximum and $v$. Suppose the program table extends the enumeration primitives, $10U+400<B$, $Q\ge1000(U+1)^2$, and $P\ge Q(3\operatorname{count}(t)-1)$. The program returns its list $W$ of top introduce plans within $$100P(|W|+1)$$ functional-machine steps.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Fun/E3.lean#L1272

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Lax689794Proofs Lax689794Proofs.Fun
open Lax689794Proofs Lax689794Proofs.Fun Lax689794Proofs.Fun.E3B
open ToVal Lib1 Lax689794Proofs.Chars CT
variable {Δ' : ℕ → Option Tm} (hΔ : Δ ⊑ Δ') (B : ℕ)
include hΔ

theorem Lax689794Proofs.Fun.E3B.wtopPlans_runs (U Q : ℕ) (hQ : 1000 * (U + 1) * (U + 1) ≤ Q) (P v : ℕ) (S : Finset ℕ) (y : List ℕ)
    (ks : List CT) (hU : sz (CT.node S y ks) ≤ U) (hM : mx (CT.node S y ks) ≤ U) (hv : v ≤ U)
    (hB : 10 * U + 400 < B) (hP : Q * (3 * CT.count (CT.node S y ks) - 1) ≤ P) :
    Runs Δ' B fWtopPlans [toVal v, toVal (CT.node S y ks)] (toVal (wtopPlans v (CT.node S y ks)))
      (100 * (P * ((wtopPlans v (CT.node S y ks)).length + 1))) := by sorry
