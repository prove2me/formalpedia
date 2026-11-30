-- Prove2me | Theorems.hex_ec.hex_9a.Thm_Lax689794Proofs_Chars_ir_aux
-- name    : Lax689794Proofs.Chars.ir_aux
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:11:37.525839+00:00
-- url     : https://prove2.me/theorems/ec9ab3d6-ebb0-5f12-b98a-2f6bc7252372
-- title:
--   An introduce step preserves characteristic locality and connectivity
-- statement:
--   Let an introduce transition for a vertex $v$ and neighbour set $N$ take a characteristic $t$ to $r$. Suppose $t$ is local to $B$, is connected, and contains no occurrence of $v$, with $v\notin B$. Then $r$ is connected and local to $B\cup\{v\}$, its vertices are exactly the old vertices together with $v$, and its root set is between the old root set and that set enlarged by $v$.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Size/Tables.lean#L387

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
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
set_option linter.unusedVariables false
open Lax689794Proofs Lax689794Proofs.Chars
open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem Lax689794Proofs.Chars.ir_aux (v : ℕ) (B : Finset ℕ) (hvB : v ∉ B) (N : Finset ℕ) {t r : CT} (h : IR v N t r) :
    Loc B t → Conn t → v ∉ verts t →
    Loc (insert v B) r ∧ Conn r ∧ (∀ u, u ∈ verts r ↔ u = v ∨ u ∈ verts t) ∧ t.S ⊆ r.S ∧ r.S ⊆ insert v t.S := by sorry
