-- Prove2me | Theorems.hex_c5.hex_49.Thm_ContinuousRectangleTilings_ProjectedArray_LiteralMoviePorts_orientedParkingClip_ordinaryRod
-- name    : ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.orientedParkingClip_ordinaryRod
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:17:17.6567+00:00
-- url     : https://prove2.me/theorems/c54911a5-02c8-5198-b763-5e95e205a9b0
-- title:
--   Rod geometry of a protected event port
-- statement:
--   A protected literal event port, oriented for parking, is an admissible stationary unary rod in the projected box. Its normal period, wall alternatives, transverse size and clearance follow from the original four-dimensional port's stock and guard bounds.
-- source:
--   Lean project Theorems/RectangleTilingsActualEventSourceParking.lean, lines 107–168. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_73.hex_e7.Def_RectangleTilingsSourceIndependentParking
import Definitions.hex_c1.hex_90.Def_RectangleTilingsMachineEmitterUnaryGeometry
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Reveal the actual local event ports in their preselected parking bank. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

namespace ContinuousRectangleTilings.PreselectedTransverseLanes

variable {ι κ η : Type} {mesh : ℕ+} {phase : Site 3}
    {B : HalfOpenLatticeBox 3} {I : Finset ι} {J : Finset κ}
    {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}



variable (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)



end ContinuousRectangleTilings.PreselectedTransverseLanes

section
namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {forward : Bool}
    {U : Finset (Site 4)} (T : LiteralMoviePorts M movie face upper bound forward U)

theorem ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.orientedParkingClip_ordinaryRod
    (B : HalfOpenLatticeBox 3) (minimum shortWidth rawBound clearance reserve : ℕ) (guard : ℤ)
    (hMinM : minimum ≤ (M : ℕ)) (hMinWidth : minimum ≤ shortWidth) (hBound : upper ≤ rawBound)
    (hClearance : clearance ≤ reserve) (hGuard : (clearance : ℤ) ≤ guard) (hReserve : 0 < reserve)
    (hWidth : ∀ p j, j ≠ T.normal p → (shortWidth : ℤ) ≤ (T.box p).upper j - (T.box p).lower j)
    (hProtect : ∀ p, EventStreamProtection B movie (T.box p) (T.normal p) reserve guard)
    (p : Fin T.count) :
    StationaryUnaryRod B (T.orientedParkingClip p) minimum rawBound clearance := by sorry
