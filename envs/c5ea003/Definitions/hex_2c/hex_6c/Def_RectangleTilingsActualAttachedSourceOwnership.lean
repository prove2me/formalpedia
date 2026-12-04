-- Prove2me | Definitions.hex_2c.hex_6c.Def_RectangleTilingsActualAttachedSourceOwnership
-- name    : RectangleTilingsActualAttachedSourceOwnership
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:01:43.087226+00:00
-- url     : https://prove2.me/theorems/2c6c7c12-269f-54de-900e-05c1b58a2ac5
-- title:
--   RectangleTilingsActualAttachedSourceOwnership

import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
import Definitions.hex_49.hex_35.Def_RectangleTilingsOrdinaryBridgeOwnership
import Definitions.hex_34.hex_40.Def_RectangleTilingsAttachedCapOriginalOwnership
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_13.hex_cd.Def_RectangleTilingsCapEventOriginalSourceJoin
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! In the attached mixed batch, the ordinary originals retain precisely
the run cells of their own literal emitted boxes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

theorem attachedOrdinaryOriginal_ownership
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    (T : EventInterval) {face : ℤ} {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie face cu cb false U)
    (event : LiteralMoviePorts M movie T.upper eu eb false V)
    {κ : Type} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin minWidth : ℕ}
    (R : FixedRunParking M movie A (backwardCapEventKeys cap event) (backwardCapEventSource cap event) J obstacle gap margin)
    (C : LiteralMovieChronology (-T.upper) (-T.lower) M)
    (hCount : C.count = (backwardCapEventKeys cap event).card)
    (D : R.UnaryParkingConnectors (P := P) C hCount (-T.lower) minWidth)
    (physical : Finset (Site 4)) (native : Finset (Site 3))
    (hRead : physical ∩ extrudedRegion movie T.lower T.width A.finsetCells = extrudedRegion movie T.lower T.width native)
    (hInside : ∀ p, (event.footprint p).finsetCells ⊆ A.finsetCells)
    (hApart : ∀ p, Disjoint (event.footprint p).finsetCells native) (p : Fin event.count) :
    let key : ↥(backwardCapEventKeys cap event) := ⟨.inr p, by simp [backwardCapEventKeys]⟩
    ((D.X key).reflect 0).cells ∩ physical = (event.box p).finsetCells ∩ physical := by
  intro key
  let X := D.X key
  let bay := T.movieOriented false
  have hCut : X.cut = bay.lower := by
    change (D.X key).outgoing.start + ((D.X key).outgoing.width : ℤ) = -T.upper
    rw [D.sourceExact key]
    exact event.orientedParkingClip_end p
  have hEnd : X.arrival + (X.arrivalWidth : ℤ) ≤ bay.upper := (D.temporal_bounds key).2.1
  have hFoot : X.outgoing.footprint = event.footprint p := D.Xfoot key
  have hInter (x y : Finset (Site 4)) : reflectRegion movie 0 (x ∩ y) = reflectRegion movie 0 x ∩ reflectRegion movie 0 y := by
    ext u
    simp only [mem_reflectRegion, Finset.mem_inter]
  have hClock : 0 - (T.lower + (T.width : ℤ)) = bay.lower := by
    have h := T.width_cast
    change _ = -T.upper
    omega
  have hRead' := congrArg (reflectRegion movie 0) hRead
  rw [hInter, reflectRegion_movie_extruded, reflectRegion_movie_extruded, hClock] at hRead'
  rw [← T.movieOriented_width false] at hRead'
  have hOwn := X.owned_cells_eq_original_clip bay A.finsetCells native (reflectRegion movie 0 physical)
    hCut hEnd (hFoot.symm ▸ hInside p) (hFoot.symm ▸ hApart p) hRead'
  have h := congrArg (reflectRegion movie 0) hOwn
  rw [hInter, hInter, reflectRegion_involutive, ← X.reflect_cells] at h
  have hSrc : reflectRegion movie 0 X.outgoing.movieCells = (event.box p).finsetCells := by
    change reflectRegion movie 0 (D.X key).outgoing.movieCells = _
    rw [D.sourceExact key]
    exact backwardCapEventSource_unoriented cap event (.inr p)
  rwa [hSrc] at h

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors


