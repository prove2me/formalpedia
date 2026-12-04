-- Prove2me | Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
-- name    : RectangleTilingsPhysicalNetworkAxes
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:50:58.558007+00:00
-- url     : https://prove2.me/theorems/ee493344-c28f-5fdc-9d4c-4fd212f044d9
-- title:
--   RectangleTilingsPhysicalNetworkAxes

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_57.hex_cc.Def_RectangleTilingsReindexRegularCharts
import Definitions.hex_a4.hex_ac.Def_RectangleTilingsReindexNativeLead
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid

/-! Put a regular transverse comb and its literal leads back in physical axes. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- The entrance label transports with the axis and keeps its orientation. -/
theorem reindex_annularArmIndex (e : Fin 3 ≃ Fin 3) (i : Fin 3) (side : Bool) :
    (fun j => annularArmIndex i side (e j)) = annularArmIndex (e.symm i) side := by
  funext j
  by_cases h : j = e.symm i
  · subst j
    rw [e.apply_symm_apply]
    simp [annularArmIndex]
  · have he : e j ≠ i := fun h' => h (e.injective (h'.trans (e.apply_symm_apply i).symm))
    simp [annularArmIndex, Function.update_of_ne h, Function.update_of_ne he]



namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g) (e : Fin 3 ≃ Fin 3)

/-- Relabel the coordinates of the full layout, including all
physical cut profiles, open arms and disjointness certificates. -/
def reindex : ProtectedNetworkLayout V E g where
  room v := (L.room v).reindex e
  roomCore v := (L.roomCore v).reindex e
  arms v := (L.arms v).image (fun a j => a (e j))
  corridor t := (L.corridor t).reindex e
  corridorCore t := (L.corridorCore t).reindex e
  axis t := e.symm (L.axis t)
  left := L.left
  right := L.right
  roomMargins v j c := by
    have h := L.roomMargins v (e j) c
    cases c with
    | none => exact h
    | some s => cases s <;> exact h
  arms_valid v a ha := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, side, rfl⟩ := mem_annularRoomArms.mp (L.arms_valid v hb)
    rw [reindex_annularArmIndex]
    exact mem_annularRoomArms.mpr ⟨e.symm j, side, rfl⟩
  corridorShell t := (L.corridorShell t).reindex e
  leftProfile t := (L.leftProfile t).reindex e
  rightProfile t := (L.rightProfile t).reindex e
  left_arm t := Finset.mem_image.mpr ⟨_, L.left_arm t, reindex_annularArmIndex _ _ _⟩
  right_arm t := Finset.mem_image.mpr ⟨_, L.right_arm t, reindex_annularArmIndex _ _ _⟩
  outer_disjoint u v hne := by
    dsimp only
    have h : ∀ i : V ⊕ E,
        Sum.elim (fun k => (L.room k).reindex e) (fun k => (L.corridor k).reindex e) i = (L.outerBox i).reindex e := by
      rintro (i | i) <;> rfl
    rw [h u, h v, HalfOpenLatticeBox.reindex_finsetCells, HalfOpenLatticeBox.reindex_finsetCells]
    exact disjoint_reindexRegion e (L.outer_disjoint hne)

theorem reindex_arena [Fintype V] [Fintype E] :
    (L.reindex e).arena = reindexRegion e L.arena := by
  unfold arena
  rw [reindexRegion_biUnion]
  apply Finset.biUnion_congr rfl
  rintro (v | t) _ <;> exact HalfOpenLatticeBox.reindex_finsetCells _ _







end ProtectedNetworkLayout

end ContinuousRectangleTilings


