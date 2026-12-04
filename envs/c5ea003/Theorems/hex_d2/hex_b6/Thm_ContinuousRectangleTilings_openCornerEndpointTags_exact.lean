-- Prove2me | Theorems.hex_d2.hex_b6.Thm_ContinuousRectangleTilings_openCornerEndpointTags_exact
-- name    : ContinuousRectangleTilings.openCornerEndpointTags_exact
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:58:26.976685+00:00
-- url     : https://prove2.me/theorems/d2b68f1d-4f60-5122-8f46-87fafdf5a308
-- title:
--   Exact native endpoint tags for a cohort cut
-- statement:
--   At a time cut the literal endpoint tags give a disjoint family of boxes covering exactly the ending footprints and the starting terminal regions. The ending and starting regions are disjoint.
-- source:
--   Lean project Theorems/RectangleTilingsOpenCornerAbsorption.lean, lines 600–673. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray

















namespace ContinuousRectangleTilings.OpenCornerArenas















end ContinuousRectangleTilings.OpenCornerArenas

theorem ContinuousRectangleTilings.openCornerEndpointTags_exact {ι : Type*} (ports : Finset ι) (A : ι → OpenCornerArenas)
    (level : ι → ℤ) (len : ι → ℕ) (z : ℤ)
    (hPart : ∀ p ∈ ports, (A p).Partitions)
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells)) :
    let tags := openCornerEndpointTags ports level len z
    let box := fun t : ι × Fin 3 => ((A t.1).terminalBoxes t.2).finsetCells
    let ending := (ports.filter fun p => level p + (len p : ℤ) = z ∧ 0 < len p).biUnion
      (fun p => (A p).footprint.finsetCells)
    let starting := (ports.filter fun p => level p = z ∧ 0 < len p).biUnion
      (fun p => (A p).gTerminal)
    (tags : Set (ι × Fin 3)).PairwiseDisjoint box ∧ tags.biUnion box = ending ∪ starting ∧
      Disjoint ending starting := by sorry
