-- Prove2me | Definitions.hex_b2.hex_b8.Def_RectangleTilingsScheduledRunPacketReflection
-- name    : RectangleTilingsScheduledRunPacketReflection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:27.623758+00:00
-- url     : https://prove2.me/theorems/b2b86d13-74f3-513e-9fe2-85bab4adf47f
-- title:
--   RectangleTilingsScheduledRunPacketReflection

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Reflect a verified movie-oriented run packet while preserving its
literal source keys and its full physical long direction. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace ContinuousRectangleTilings

def EventInterval.reflectTime (W : EventInterval) (c : ℤ) : EventInterval :=
  ⟨c - W.upper, c - W.lower, by have h := W.ordered; omega⟩

theorem directionalRunWindowLower_reflect (A B : HalfOpenLatticeBox 4)
    (movie : Fin 4) (band : EventInterval) (c : ℤ) :
    directionalRunWindowLower (A.reflect movie c) (B.reflect movie c) movie (band.reflectTime c) =
      c - directionalRunWindowUpper A B movie band := by
  simp only [directionalRunWindowLower, directionalRunWindowUpper, HalfOpenLatticeBox.reflect,
    Function.update_self, EventInterval.reflectTime]
  split_ifs <;> omega

theorem directionalRunWindowUpper_reflect (A B : HalfOpenLatticeBox 4)
    (movie : Fin 4) (band : EventInterval) (c : ℤ) :
    directionalRunWindowUpper (A.reflect movie c) (B.reflect movie c) movie (band.reflectTime c) =
      c - directionalRunWindowLower A B movie band := by
  simp only [directionalRunWindowLower, directionalRunWindowUpper, HalfOpenLatticeBox.reflect,
    Function.update_self, EventInterval.reflectTime]
  split_ifs <;> omega

theorem runBandLower_reflect (A : HalfOpenLatticeBox 4)
    (movie : Fin 4) (band : EventInterval) (top : ℕ) (c : ℤ) :
    runBandLower (A.reflect movie c) movie top (band.reflectTime c) = c - runBandUpper A movie top band := by
  simp only [runBandLower, runBandUpper, HalfOpenLatticeBox.reflect, Function.update_self,
    EventInterval.reflectTime]
  split_ifs <;> omega

theorem runBandUpper_reflect (A : HalfOpenLatticeBox 4)
    (movie : Fin 4) (band : EventInterval) (bottom : ℕ) (c : ℤ) :
    runBandUpper (A.reflect movie c) movie bottom (band.reflectTime c) = c - runBandLower A movie bottom band := by
  simp only [runBandLower, runBandUpper, HalfOpenLatticeBox.reflect, Function.update_self,
    EventInterval.reflectTime]
  split_ifs <;> omega

namespace ScheduledRunFootprint

def fromReflect {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion : ℕ} {band : EventInterval} (c : ℤ) (hn : normal ≠ movie)
    (F : ScheduledRunFootprint (A.reflect movie c) (B.reflect movie c) movie normal
      M top bottom expansion (band.reflectTime c)) :
    ScheduledRunFootprint A B movie normal M bottom top expansion band where
  reserve := F.reserve.reflect movie c
  geometry := by
    have hA : (A.reflect movie c).reflect movie c = A := HalfOpenLatticeBox.axisReflection_involutive movie c A
    have hB : (B.reflect movie c).reflect movie c = B := HalfOpenLatticeBox.axisReflection_involutive movie c B
    have hNest := F.geometry.in_ambient.axisReflect movie c
    have hContains := F.geometry.contains_hole.axisReflect movie c
    rw [hA] at hNest
    rw [hB] at hContains
    have hlo := F.geometry.movie_window.1
    have hhi := F.geometry.movie_window.2
    rw [directionalRunWindowLower_reflect] at hlo
    rw [directionalRunWindowUpper_reflect] at hhi
    have hlB := F.geometry.in_band.1
    have hhB := F.geometry.in_band.2
    rw [runBandLower_reflect] at hlB
    rw [runBandUpper_reflect] at hhB
    refine ⟨hNest, hContains, ?_, ?_, ?_, ?_⟩
    · simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      exact ⟨by omega, by omega⟩
    · simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      exact ⟨by omega, by omega⟩
    · have h := F.geometry.normal_exact
      simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hn] using h
    · intro j hj hj'
      rw [F.reserve.reflect_width_eq]
      exact F.geometry.transverse_width j hj hj'
  periodic_base := by
    intro j hj
    rw [F.reserve.reflect_width_eq]
    exact F.periodic_base j hj

end ScheduledRunFootprint

namespace ScheduledRunPortPacket

def fromReflect {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion a K : ℕ} {band : EventInterval} (c : ℤ) (hn : normal ≠ movie)
    (Q : ScheduledRunPortPacket P (A.reflect movie c) (B.reflect movie c) movie normal
      M top bottom expansion a K (band.reflectTime c)) :
    ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band where
  toScheduledRunFootprint := Q.toScheduledRunFootprint.fromReflect c hn
  count := Q.count
  port := fun p => (Q.port p).reflect movie c
  count_le := Q.count_le
  port_normal := by
    intro p
    simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne hn] using Q.port_normal p
  port_minimum := by
    intro p j hj
    rw [(Q.port p).reflect_width_eq]
    exact Q.port_minimum p j hj
  port_disjoint := by
    intro p q hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rw [← reflectRegion_box, mem_reflectRegion] at hu hv
    exact Finset.disjoint_left.mp (Q.port_disjoint hne) hu hv
  avoids_hole := by
    have hB : reflectRegion movie c (B.reflect movie c).finsetCells = B.finsetCells := by
      rw [reflectRegion_box]
      exact congrArg HalfOpenLatticeBox.finsetCells (HalfOpenLatticeBox.axisReflection_involutive movie c B)
    have hRead := reflectRegion_biUnion_boxes movie c (Finset.univ : Finset (Fin Q.count)) Q.port
    rw [← hB, ← hRead]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp Q.avoids_hole ((mem_reflectRegion _ _ _ _).mp hx) ((mem_reflectRegion _ _ _ _).mp hy)
  footprint := by
    have hB : reflectRegion movie c (B.reflect movie c).finsetCells = B.finsetCells := by
      rw [reflectRegion_box]
      exact congrArg HalfOpenLatticeBox.finsetCells (HalfOpenLatticeBox.axisReflection_involutive movie c B)
    have hRead := reflectRegion_biUnion_boxes movie c (Finset.univ : Finset (Fin Q.count)) Q.port
    change B.finsetCells ∪ Finset.univ.biUnion (fun p => ((Q.port p).reflect movie c).finsetCells) ⊆
      (Q.reserve.reflect movie c).finsetCells
    have hW : reflectRegion movie c Q.reserve.finsetCells = (Q.reserve.reflect movie c).finsetCells :=
      reflectRegion_box _ _ _
    rw [← hB, ← hRead, ← hW, ← reflectRegion_union]
    intro x hx
    exact (mem_reflectRegion _ _ _ _).mpr (Q.footprint ((mem_reflectRegion _ _ _ _).mp hx))
  positive := by
    have hB : reflectRegion movie c (B.reflect movie c).finsetCells = B.finsetCells := by
      rw [reflectRegion_box]
      exact congrArg HalfOpenLatticeBox.finsetCells (HalfOpenLatticeBox.axisReflection_involutive movie c B)
    have hRead := reflectRegion_biUnion_boxes movie c (Finset.univ : Finset (Fin Q.count)) Q.port
    have h := Q.positive.reflect movie c
    rw [reflectRegion_sdiff, reflectRegion_union, hB, hRead, reflectRegion_box] at h
    exact h

end ScheduledRunPortPacket

end ContinuousRectangleTilings


