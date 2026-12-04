-- Prove2me | Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
-- name    : RectangleTilingsArrayWordCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:54.439161+00:00
-- url     : https://prove2.me/theorems/d8ee9c4a-deb5-5e15-bc1b-9e21b74abbe6
-- title:
--   RectangleTilingsArrayWordCatalogue

import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_14.hex_15.Def_RectangleTilingsArrayHeightGroups
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The array word budget depends on the endpoint counts and residues. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

variable {P : Finset (Box 4)}

def Atom.phaseAnchor (M : ℕ+) (a : Atom P) : Atom P :=
  { a with anchor := fun j => a.anchor j % ((M : ℕ) : ℤ) }









def inventoryHeight (s : Multiset (Atom P)) : ℕ := by
  classical
  exact s.toFinset.sup Atom.height

inductive HeightGroupedArrayTrace (M : ℕ+) (i : Fin 4) :
    ℕ → ℕ → ℕ → Multiset (Atom P) → Multiset (Atom P) → Prop
  | nil (s : Multiset (Atom P)) : HeightGroupedArrayTrace M i 0 s.card (inventoryHeight s) s s
  | append {s t u : Multiset (Atom P)} {n K H : ℕ} :
      HeightGroupedArrayTrace M i n K H s t → HeightGroupedArrayStep M i t u →
      HeightGroupedArrayTrace M i (n + 1) (max K u.card) (max H (inventoryHeight u)) s u





def arrayEndpointAlphabet (P : Finset (Box 4)) (M : ℕ+) (height : ℕ) : Finset (Atom P) := by
  classical
  exact (Finset.univ : Finset (↥P × (Fin 3 → Fin (M : ℕ)) × Fin (height + 1))).image
    (fun p => ⟨p.1, fun j => ((p.2.1 j).val : ℤ), p.2.2.val⟩)



 def shortInventories (W : Finset (Atom P)) (N : ℕ) : Finset (Multiset (Atom P)) := by
  classical
  exact (N • W.val).powerset.toFinset





end ContinuousRectangleTilings.ProjectedArray


