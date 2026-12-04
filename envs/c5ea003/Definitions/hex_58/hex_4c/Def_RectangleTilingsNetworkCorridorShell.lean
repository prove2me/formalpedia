-- Prove2me | Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
-- name    : RectangleTilingsNetworkCorridorShell
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:24:26.154026+00:00
-- url     : https://prove2.me/theorems/584ce49c-e6c0-5940-901e-740420c33d84
-- title:
--   RectangleTilingsNetworkCorridorShell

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-!
# Nested straight network corridors

The inner corridor retains both literal normal endpoints. Its two
transverse strips have aligned margins, giving eight shell cells.
At a matching room face the annular cross-section attaches to the
room's retained edge and corner cells, and the inner corridor meets
the removed centre arm.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure StraightCorridorShell (outer core : HalfOpenLatticeBox 3) (axis : Fin 3) (g : ℤ) : Prop where
  lower_end : core.lower axis = outer.lower axis
  upper_end : core.upper axis = outer.upper axis
  length : g ≤ outer.upper axis - outer.lower axis
  transverse : ∀ j ≠ axis, ∀ c,
    g ≤ (annularGridInterval outer core j c).2 - (annularGridInterval outer core j c).1

namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}

theorem nested (G : StraightCorridorShell outer core axis g) (hg : 0 ≤ g) :
    core.IsNestedIn outer := by
  intro j
  by_cases hj : j = axis
  · subst j
    rw [G.lower_end, G.upper_end]
    exact ⟨le_rfl, sub_nonneg.mp (hg.trans G.length), le_rfl⟩
  · have hL := G.transverse j hj (some false)
    have hC := G.transverse j hj none
    have hR := G.transverse j hj (some true)
    simp only [annularGridInterval] at hL hC hR
    omega











end StraightCorridorShell





/-- The exact four transverse endpoints agree at a room's corridor
interface. Side true uses the room's upper face. -/
structure CorridorRoomProfile (outer core room roomCore : HalfOpenLatticeBox 3)
    (axis : Fin 3) (side : Bool) : Prop where
  end_face : if side then room.upper axis = outer.lower axis else outer.upper axis = room.lower axis
  transverse : ∀ j ≠ axis, room.lower j = outer.lower j ∧ room.upper j = outer.upper j ∧
    roomCore.lower j = core.lower j ∧ roomCore.upper j = core.upper j

namespace CorridorRoomProfile

variable {outer core room roomCore : HalfOpenLatticeBox 3} {axis : Fin 3} {side : Bool}







end CorridorRoomProfile



/-- The core room and its open arms are precisely the room's inner
network region. -/
def roomInnerNetwork (room core : HalfOpenLatticeBox 3) (removed : Finset AnnularRoomIndex) :
    Finset (Site 3) :=
  core.finsetCells ∪ removed.biUnion (fun c => (annularGridCell room core c).finsetCells)

theorem retainedRoom_partition_innerNetwork {room core : HalfOpenLatticeBox 3} {g : ℤ}
    (hRoom : AnnularRoomMargins room core g) (hg : 0 < g)
    {removed : Finset AnnularRoomIndex} (hRemoved : removed ⊆ annularRoomArms) :
    let U := (Finset.univ : Finset (AnnularRetainedRoom room core removed)).biUnion (fun c => c.cell.finsetCells)
    let N := roomInnerNetwork room core removed
    Disjoint U N ∧ U ∪ N = room.finsetCells := by
  dsimp only
  have hn := hRoom.nested hg.le
  have hr := hRemoved.trans (annularRoomArms_subset_choices hRoom hg)
  rw [AnnularRetainedRoom.cover hn hr]
  let arms := removed.biUnion (fun c => (annularGridCell room core c).finsetCells)
  have ha : arms ⊆ room.finsetCells := by
    intro u hu
    obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp hu
    have h : u ∈ (annularGridChoices room core).biUnion (fun c => (annularGridCell room core c).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨c, hr hc, huc⟩
    rw [annularGridCells_cover hn] at h
    exact (Finset.mem_sdiff.mp h).1
  unfold roomInnerNetwork
  change Disjoint ((room.finsetCells \ core.finsetCells) \ arms) (core.finsetCells ∪ arms) ∧
    ((room.finsetCells \ core.finsetCells) \ arms) ∪ (core.finsetCells ∪ arms) = room.finsetCells
  rw [sdiff_sdiff]
  exact ⟨Finset.sdiff_disjoint, Finset.sdiff_union_of_subset
    (Finset.union_subset hn.finsetCells_subset ha)⟩

/-- Build an actual outer corridor and its inner interval between two
aligned vertex profiles. Only the length along the joining axis varies. -/
theorem straightCorridor_between_rooms
    (left leftCore right rightCore : HalfOpenLatticeBox 3) (axis : Fin 3) (g : ℤ)
    (hL : AnnularRoomMargins left leftCore g)
    (hLength : g ≤ right.lower axis - left.upper axis)
    (hAligned : ∀ j ≠ axis, left.lower j = right.lower j ∧ left.upper j = right.upper j ∧
      leftCore.lower j = rightCore.lower j ∧ leftCore.upper j = rightCore.upper j) :
    let outer := left.axisSlab axis (left.upper axis) (right.lower axis)
    let core := leftCore.axisSlab axis (left.upper axis) (right.lower axis)
    StraightCorridorShell outer core axis g ∧
      CorridorRoomProfile outer core left leftCore axis true ∧
      CorridorRoomProfile outer core right rightCore axis false := by
  dsimp only
  let outer := left.axisSlab axis (left.upper axis) (right.lower axis)
  let core := leftCore.axisSlab axis (left.upper axis) (right.lower axis)
  have hOuterL : outer.lower axis = left.upper axis := by simp [outer, HalfOpenLatticeBox.axisSlab]
  have hOuterR : outer.upper axis = right.lower axis := by simp [outer, HalfOpenLatticeBox.axisSlab]
  have hLeft (j : Fin 3) (hj : j ≠ axis) :
      left.lower j = outer.lower j ∧ left.upper j = outer.upper j ∧
        leftCore.lower j = core.lower j ∧ leftCore.upper j = core.upper j := by
    simp [outer, core, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hS : StraightCorridorShell outer core axis g := by
    refine ⟨by simp [outer, core, HalfOpenLatticeBox.axisSlab],
      by simp [outer, core, HalfOpenLatticeBox.axisSlab], by rwa [hOuterL, hOuterR], ?_⟩
    intro j hj c
    obtain ⟨l, u, l', u'⟩ := hLeft j hj
    cases c with
    | none => simpa only [annularGridInterval, ← l', ← u'] using hL j none
    | some c =>
      cases c
      · simpa only [annularGridInterval, ← l, ← l'] using hL j (some false)
      · simpa only [annularGridInterval, ← u, ← u'] using hL j (some true)
  refine ⟨hS, ⟨hOuterL.symm, hLeft⟩, ⟨hOuterR, ?_⟩⟩
  intro j hj
  obtain ⟨l, u, l', u'⟩ := hAligned j hj
  obtain ⟨m, n, m', n'⟩ := hLeft j hj
  exact ⟨l.symm.trans m, u.symm.trans n, l'.symm.trans m', u'.symm.trans n'⟩

namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}





theorem partition (G : StraightCorridorShell outer core axis g) (hg : 0 ≤ g) :
    let U := (annularGridChoices outer core).biUnion (fun c => (annularGridCell outer core c).finsetCells)
    Disjoint U core.finsetCells ∧ U ∪ core.finsetCells = outer.finsetCells := by
  dsimp only
  rw [annularGridCells_cover (G.nested hg)]
  exact ⟨Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (G.nested hg).finsetCells_subset⟩

end StraightCorridorShell































end ContinuousRectangleTilings


