-- Prove2me | Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
-- name    : RectangleTilingsScheduledMovieRealization
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:46:40.784907+00:00
-- url     : https://prove2.me/theorems/02e6e01d-e970-5fd0-8b06-c9b762658149
-- title:
--   RectangleTilingsScheduledMovieRealization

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
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! The actual complete physical run realization, independent of the
legacy packet's emission convention. Ports and positive complements
always refer to the actual selected reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

structure ScheduledRunPortPacket (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M bottom top expansion a K : ℕ) (band : EventInterval)
    extends ScheduledRunFootprint A B movie normal M bottom top expansion band where
  count : ℕ
  port : Fin count → HalfOpenLatticeBox 4
  count_le : count ≤ K
  port_normal : ∀ p, B.lower normal ≤ (port p).lower normal ∧
    (port p).upper normal ≤ B.upper normal
  port_minimum : ∀ p j, j ≠ normal → (a : ℤ) ≤ (port p).upper j - (port p).lower j
  port_disjoint : Pairwise fun p q => Disjoint (port p).finsetCells (port q).finsetCells
  avoids_hole : Disjoint B.finsetCells (Finset.univ.biUnion fun p => (port p).finsetCells)
  footprint : B.finsetCells ∪ (Finset.univ.biUnion fun p => (port p).finsetCells) ⊆ reserve.finsetCells
  positive : FiniteRegionTiling P (reserve.finsetCells \
    (B.finsetCells ∪ (Finset.univ.biUnion fun p => (port p).finsetCells)))

def ScheduledRunPortPacket.ports {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval}
    (R : ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band) : Finset (Site 4) :=
  Finset.univ.biUnion fun p => (R.port p).finsetCells



def OrientedScheduledRunPacket.toRunFootprint {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval} {forward : Bool}
    (R : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band forward) :
    ScheduledRunFootprint A B movie normal M bottom top expansion band :=
  ⟨R.reserve, R.geometry, R.periodic_base⟩

def OrientedScheduledRunPacket.toRunPortPacket {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4}
    {movie normal : Fin 4} {M bottom top expansion a K : ℕ} {band : EventInterval} {forward : Bool}
    (R : OrientedScheduledRunPacket P A B movie normal M bottom top expansion a K band forward) :
    ScheduledRunPortPacket P A B movie normal M bottom top expansion a K band where
  toScheduledRunFootprint := R.toRunFootprint
  count := R.count
  port := R.port
  count_le := R.count_le
  port_normal := fun p => ⟨(R.port_geometry p).1.ge, (R.port_geometry p).2.1.le⟩
  port_minimum := fun p => (R.port_geometry p).2.2.2
  port_disjoint := R.port_disjoint
  avoids_hole := R.avoids_hole
  footprint := R.footprint
  positive := R.positive

structure ScheduledMovieRealization {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
    {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {movie : Fin 4} {M : ℕ+} {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK) where
  expansion : ℕ
  minSide : ℕ
  portBound : ℕ
  packet : ∀ r : PhysicalRunIndex I kind, ScheduledRunPortPacket P A (B r.val) movie (physicalRunAxis r).val M
    bottom top expansion minSide portBound (S.band (S.assign r))
  run_disjoint : Pairwise fun p q => Disjoint (packet p).reserve.finsetCells (packet q).reserve.finsetCells
  run_avoids_physical : ∀ p q, q ∈ I → p.val ≠ q → Disjoint (packet p).reserve.finsetCells (B q).finsetCells

namespace ScheduledMovieRealization

open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}





def runFootprint (R : ScheduledMovieRealization S) (r : PhysicalRunIndex I kind) :
    ScheduledRunFootprint A (B r.val) movie (physicalRunAxis r).val M bottom top R.expansion (S.band (S.assign r)) :=
  (R.packet r).toScheduledRunFootprint

def physicalBox (R : ScheduledMovieRealization S) (p : ι) : HalfOpenLatticeBox 4 :=
  if h : p ∈ I ∧ (kind p).isBaseRun = true then (R.packet ⟨p, h⟩).reserve else B p

def rawPhysical (_R : ScheduledMovieRealization S) : Finset (Site 4) := I.biUnion fun p => (B p).finsetCells

def wrappedPhysical (R : ScheduledMovieRealization S) : Finset (Site 4) := I.biUnion fun p => (R.physicalBox p).finsetCells

def runChannels (R : ScheduledMovieRealization S) : Finset (Site 4) :=
  (physicalRunInventory I kind).biUnion fun r => (R.packet r).ports





end ScheduledMovieRealization
end ContinuousRectangleTilings


