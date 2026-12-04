-- Prove2me | Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
-- name    : RectangleTilingsScheduledUnaryParking
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:00:21.225864+00:00
-- url     : https://prove2.me/theorems/8a51b165-ab9d-5dba-99a6-04973aebb315
-- title:
--   RectangleTilingsScheduledUnaryParking

import Mathlib.Data.Finset.Sort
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_4e.hex_9d.Def_RectangleTilingsEventUnaryParkingJoin
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering

/-!
# Unary parking in the scheduled collar

The original ports determine the direction of time. In either orientation
the collar begins at the emission face and has its actual scheduled
width. The number of slots is exactly the number of literal ports.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace EventInterval

def movieOriented (W : EventInterval) (forward : Bool) : EventInterval :=
  if forward then W else ⟨-W.upper, -W.lower, neg_le_neg W.ordered⟩

theorem movieOriented_width (W : EventInterval) (forward : Bool) :
    (W.movieOriented forward).width = W.width := by
  cases forward
  · apply Int.ofNat_inj.mp
    rw [EventInterval.width_cast, EventInterval.width_cast]
    change -W.lower - -W.upper = W.upper - W.lower
    ring
  · rfl



end EventInterval

namespace ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
  {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U)

def orientedParkingClip (p : Fin T.count) : PeriodicMovieClip M movie :=
  let X := T.asPeriodicMovieClip p
  X.atFace (if forward then X.start else -(X.start + (X.width : ℤ))) X.width

theorem orientedParkingClip_end (p : Fin T.count) :
    (T.orientedParkingClip p).start + ((T.orientedParkingClip p).width : ℤ) =
      if forward then face else -face := by
  have hStart := T.asPeriodicMovieClip_endpoints p
  change (if forward then (T.asPeriodicMovieClip p).start
    else -((T.asPeriodicMovieClip p).start + ((T.asPeriodicMovieClip p).width : ℤ))) +
    ((T.asPeriodicMovieClip p).width : ℤ) = _
  by_cases h : forward = true
  · simp only [if_pos h] at hStart ⊢
    change (T.asPeriodicMovieClip p).start = face - ((T.asPeriodicMovieClip p).width : ℤ) at hStart
    omega
  · simp only [if_neg h] at hStart ⊢
    omega

theorem orientedParkingClip_region (p : Fin T.count) :
    (T.orientedParkingClip p).movieCells =
      if forward then (T.box p).finsetCells else reflectRegion movie 0 (T.box p).finsetCells := by
  by_cases h : forward = true
  · rw [if_pos h, ← T.asPeriodicMovieClip_cells]
    simp only [orientedParkingClip, if_pos h]
    rfl
  · rw [if_neg h, ← T.asPeriodicMovieClip_cells]
    rw [PeriodicMovieClip.movieCells, PeriodicMovieClip.movieCells, reflectRegion_movie_extruded]
    simp only [orientedParkingClip, PeriodicMovieClip.atFace, if_neg h,
      zero_sub]

end ProjectedArray.LiteralMoviePorts

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)



end ScheduledDirectionalMovie
end ContinuousRectangleTilings


