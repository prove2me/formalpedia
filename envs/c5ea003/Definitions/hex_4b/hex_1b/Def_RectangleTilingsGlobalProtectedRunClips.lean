-- Prove2me | Definitions.hex_4b.hex_1b.Def_RectangleTilingsGlobalProtectedRunClips
-- name    : RectangleTilingsGlobalProtectedRunClips
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:00.241004+00:00
-- url     : https://prove2.me/theorems/4b1b1a22-2b44-58e7-a814-8d134f9628a9
-- title:
--   RectangleTilingsGlobalProtectedRunClips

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_a4.hex_4e.Def_RectangleTilingsProtectedRunBatchReadback
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_a1.hex_35.Def_RectangleTilingsActualRunSourcePorts
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts

/-! A single global key for each real split-aware source, before any
parking.  The short-side bound is the actual export bound, rather than
the possibly much larger scheduled wrapper width. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace ContinuousRectangleTilings

open scoped Classical
open ProjectedArray

def ProtectedRunSource.literalPorts_withBound
    {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M : ℕ+} {bottom top expansion a K buffer : ℕ} {band : EventInterval} {forward : Bool}
    (Q : ProtectedRunSource P A B movie normal M bottom top expansion a K buffer band forward)
    (ha : 0 < a) (hn : normal ≠ movie) (upper : ℕ)
    (hWidth : ∀ p j, j ≠ normal → (Q.packet.port p).upper j - (Q.packet.port p).lower j ≤ (upper : ℤ)) :
    LiteralMoviePorts M movie (if forward then band.upper else band.lower) upper K forward Q.packet.ports where
  count := Q.packet.count
  count_le := Q.packet.count_le
  box := Q.packet.port
  normal := fun _ => normal
  normal_ne := fun _ => hn
  normal_pos p := (Q.normal_periodic p).1
  periodic p := (Q.normal_periodic p).2
  transverse p j hj := ⟨(Int.natCast_pos.mpr ha).trans_le (Q.packet.port_minimum p j hj), hWidth p j hj⟩
  on_face := Q.on_face
  disjoint := Q.packet.port_disjoint
  cover := rfl

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK expansion a K buffer : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK)
  (direction : Finset (PhysicalMovieEvent ι) → Bool)
  (Q : ∀ r : PhysicalRunIndex I kind,
    ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top expansion a K buffer
      (S.band (S.assign r)) (direction (S.assign r)))

abbrev ProtectedRunPortKey := Σ r : ↥(physicalRunInventory I kind), Fin (Q r.val).packet.count



def protectedRunPortClip (ha : 0 < a) (upper : ℕ)
    (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
      ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))
    (p : S.ProtectedRunPortKey direction Q) : PeriodicMovieClip M movie :=
  ((Q p.1.val).literalPorts_withBound ha (physicalRunAxis p.1.val).property upper (hWidth p.1.val)).asPeriodicMovieClip p.2

variable (ha : 0 < a) (upper : ℕ)
  (hWidth : ∀ r p j, j ≠ (physicalRunAxis r).val →
    ((Q r).packet.port p).upper j - ((Q r).packet.port p).lower j ≤ (upper : ℤ))

theorem protectedRunPortClip_cells (p : S.ProtectedRunPortKey direction Q) :
    (S.protectedRunPortClip direction Q ha upper hWidth p).movieCells = ((Q p.1.val).packet.port p.2).finsetCells :=
  ((Q p.1.val).literalPorts_withBound ha (physicalRunAxis p.1.val).property upper (hWidth p.1.val)).asPeriodicMovieClip_cells p.2



theorem protectedRunPortClip_nested (p : S.ProtectedRunPortKey direction Q) :
    (S.protectedRunPortClip direction Q ha upper hWidth p).footprint.IsNestedIn (projectedLatticeBox A movie) := by
  have hPos (j : Fin 4) : ((Q p.1.val).packet.port p.2).lower j < ((Q p.1.val).packet.port p.2).upper j := by
    by_cases hj : j = (physicalRunAxis p.1.val).val
    · subst j; exact ((Q p.1.val).normal_periodic p.2).1
    · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le ((Q p.1.val).packet.port_minimum p.2 j hj))
  have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPos ((Q p.1.val).packet.port_in_reserve p.2)
  intro j
  have hA := (Q p.1.val).packet.geometry.in_ambient (movie.succAbove j)
  exact ⟨hA.1.trans (h _).1, (hPos _).le, (h _).2.trans hA.2.2⟩









theorem protectedRunPortClips_cover :
    (Finset.univ : Finset (S.ProtectedRunPortKey direction Q)).biUnion
      (fun p => (S.protectedRunPortClip direction Q ha upper hWidth p).movieCells) =
      (physicalRunInventory I kind).biUnion (fun r => (Q r).packet.ports) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p.1.val, p.1.property,
      Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, (S.protectedRunPortClip_cells direction Q ha upper hWidth p) ▸ hx⟩⟩
  · intro hx
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨⟨⟨r, hr⟩, p⟩, Finset.mem_univ _, ?_⟩
    rw [S.protectedRunPortClip_cells]
    exact hx

theorem protectedRunPortClips_cover_realization (W : ScheduledMovieRealization S)
    (hPorts : ∀ r, (W.packet r).ports = (Q r).packet.ports) :
    (Finset.univ : Finset (S.ProtectedRunPortKey direction Q)).biUnion
      (fun p => (S.protectedRunPortClip direction Q ha upper hWidth p).movieCells) = W.runChannels := by
  rw [S.protectedRunPortClips_cover direction Q ha upper hWidth]
  apply Finset.biUnion_congr rfl
  intro r _
  exact (hPorts r).symm

end ScheduledDirectionalMovie
end ContinuousRectangleTilings


