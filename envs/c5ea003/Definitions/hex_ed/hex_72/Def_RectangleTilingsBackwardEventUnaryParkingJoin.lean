-- Prove2me | Definitions.hex_ed.hex_72.Def_RectangleTilingsBackwardEventUnaryParkingJoin
-- name    : RectangleTilingsBackwardEventUnaryParkingJoin
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:02:13.441219+00:00
-- url     : https://prove2.me/theorems/ed72fba7-ef72-5126-a639-c34cdbeb414c
-- title:
--   RectangleTilingsBackwardEventUnaryParkingJoin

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
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_52.hex_00.Def_RectangleTilingsArrayMovieReflection
import Definitions.hex_4e.hex_9d.Def_RectangleTilingsEventUnaryParkingJoin
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection

/-!
# Exact backward handoff from a parking collar to its original event

The reflection returns both stages to their literal position in the
real movie. The set of positive connector cells remains one inventory,
including the event's complete originally emitted terminals.
-/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ProjectedArray.LiteralMoviePorts.orientedParkingClip_familyCover
    {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ}
    {forward : Bool} {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U) :
    (Finset.univ : Finset (Fin T.count)).biUnion (fun p => (T.orientedParkingClip p).movieCells) =
      if forward then U else reflectRegion movie 0 U := by
  by_cases h : forward = true
  · rw [if_pos h]
    calc
      _ = Finset.univ.biUnion (fun p => (T.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => by rw [T.orientedParkingClip_region p, if_pos h]
      _ = U := T.cover
  · rw [if_neg h]
    calc
      _ = Finset.univ.biUnion (fun p => reflectRegion movie 0 (T.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => by rw [T.orientedParkingClip_region p, if_neg h]
      _ = reflectRegion movie 0 (Finset.univ.biUnion fun p => (T.box p).finsetCells) :=
        (reflectRegion_biUnion movie 0 _ _).symm
      _ = reflectRegion movie 0 U := congrArg (reflectRegion movie 0) T.cover

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem prepend_reflectedParking_before_literal_emission {scale : ℕ}
    (A before after : ArrayBoundary P movie scale) (time : ℤ) (height : ℕ) (hTime : time = -start)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hJoin : (A.reflectHeight C.height).PhaseMatched M before)
    (eventPhysical U : Finset (Site 4)) (parkPhysical : Finset (Site 3))
    (hSource : reflectRegion movie 0 (I.biUnion (fun p => (source p).movieCells)) = U)
    (hFace : ∀ p ∈ I, (source p).start + ((source p).width : ℤ) = start) :
    let streams := (Finset.univ.biUnion fun p : ↥I => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := streams.filter fun u => start ≤ u movie ∧ u movie < finish
    PositiveArrayStage ambient.finsetCells before after (eventPhysical ∪ U) time height →
    PositiveArrayStage ambient.finsetCells A A (extrudedRegion movie start C.height parkPhysical ∪ reserve) start C.height →
    PositiveArrayStage ambient.finsetCells (A.reflectHeight C.height) (after.shiftHeight C.height)
      ((extrudedRegion movie (-finish) C.height parkPhysical ∪ eventPhysical) ∪
        reflectRegion movie 0 (streams.filter (fun u => u movie < finish)))
      (-finish) (C.height + height) := by
  intro streams reserve hEvent hPark
  have hCut : start + (C.height : ℤ) = finish := by
    have h := C.height_cast
    omega
  have hEnd : -finish + (C.height : ℤ) = time := by omega
  have hPhysical := reflectRegion_movie_extruded movie 0 start C.height parkPhysical
  rw [zero_sub, hCut] at hPhysical
  have hPark' := hPark.reflect 0
  rw [zero_sub, hCut, reflectRegion_union, hPhysical] at hPark'
  have hEvent' : PositiveArrayStage ambient.finsetCells before after (eventPhysical ∪ U)
      (-finish + (C.height : ℤ)) height := hEnd.symm ▸ hEvent
  have hPeriod : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hWhole := hPark'.append hEvent' hM hPeriod hJoin
  have hRead : streams.filter (fun u => u movie < finish) =
      (I.biUnion fun p => (source p).movieCells) ∪ reserve := D.emission_and_interior_readback hFace
  have hRegion :
      (extrudedRegion movie (-finish) C.height parkPhysical ∪ reflectRegion movie 0 reserve) ∪
        (eventPhysical ∪ U) =
      (extrudedRegion movie (-finish) C.height parkPhysical ∪ eventPhysical) ∪
        reflectRegion movie 0 (streams.filter (fun u => u movie < finish)) := by
    rw [hRead, reflectRegion_union, hSource]
    ext u
    simp only [Finset.mem_union]
    tauto
  exact hRegion ▸ hWhole

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings


