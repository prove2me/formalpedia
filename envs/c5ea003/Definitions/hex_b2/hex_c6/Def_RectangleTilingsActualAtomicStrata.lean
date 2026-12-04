-- Prove2me | Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
-- name    : RectangleTilingsActualAtomicStrata
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:52:30.457481+00:00
-- url     : https://prove2.me/theorems/b2c699f3-ff33-53e2-a590-fd3f291d558b
-- title:
--   RectangleTilingsActualAtomicStrata

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_48.hex_3d.Def_RectangleTilingsSignedPositiveCorrections
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition

/-!
# Actual finite endpoint atoms and full normal-owner strata

Atoms are cut by literal endpoints of nearby assigned coarse boxes. Their
positive widths are consequences of regulated level separation. The atom
containing a reference coordinate can be chosen inside that reference's
actual coarse owner, so its reach is at most three coarse scales.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def actualEndpointLevels {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (A : ℕ) (center : Site d) (i : Fin d) : Finset ℤ :=
  (nearbyAssignedBoxes F x A center).image (fun B => B.lower i) ∪
    (nearbyAssignedBoxes F x A center).image (fun B => B.upper i)

theorem mem_actualEndpointLevels {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (i : Fin d) (a : ℤ) :
    a ∈ actualEndpointLevels F x A center i ↔
      ∃ B ∈ nearbyAssignedBoxes F x A center, a = B.lower i ∨ a = B.upper i := by
  simp only [actualEndpointLevels, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact ⟨B, hB, Or.inl rfl⟩
    · exact ⟨B, hB, Or.inr rfl⟩
  · rintro ⟨B, hB, h | h⟩
    · exact Or.inl ⟨B, hB, h.symm⟩
    · exact Or.inr ⟨B, hB, h.symm⟩



theorem nearbyAssignedBoxes_site_witness {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) {B : HalfOpenLatticeBox d} (hB : B ∈ nearbyAssignedBoxes F x A center) :
    ∃ w, F.boxAt x w = B ∧ CoordinateDistLE (A * F.scale) w center := by
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hB
  obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨center + delta, he, ?_⟩
  intro i
  simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube delta).mp hd i



structure FiniteEndpointAtom (levels : Finset ℤ) (lo hi : ℤ) : Prop where
  lower_mem : lo ∈ levels
  upper_mem : hi ∈ levels
  positive : lo < hi
  no_interior : ∀ z ∈ levels, ¬ (lo < z ∧ z < hi)









/-- A box has one such atom in each free coordinate; cut coordinates retain
their literal old interval. -/
structure ActualAtomicStratum {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) (cuts : Finset (Fin d)) where
  box : HalfOpenLatticeBox d
  cut_interval : ∀ i ∈ cuts, box.lower i = B.lower i ∧ box.upper i = B.upper i
  free_atom : ∀ i ∉ cuts, FiniteEndpointAtom (actualEndpointLevels F x 3 B.lower i)
    (box.lower i) (box.upper i)
  nested : B.IsNestedIn box
  near : ∀ u ∈ box.cells, CoordinateDistLE (3 * F.scale) u B.lower







def actualCoreCuts {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (B : HalfOpenLatticeBox d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => ∃ level ∈ actualEndpointLevels F x 3 B.lower i,
    B.lower i < level ∧ level < B.upper i)







end ContinuousRectangleTilings


