-- Prove2me | Theorems.hex_7f.hex_ed.Thm_ContinuousRectangleTilings_ProjectedArray_BilateralMachineUnaryParking_exists_uniform_collectorBridges
-- name    : ContinuousRectangleTilings.ProjectedArray.BilateralMachineUnaryParking.exists_uniform_collectorBridges
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:16:10.049523+00:00
-- url     : https://prove2.me/theorems/7feddbab-0ed9-5604-8918-a63927b1fd70
-- title:
--   Collector bridges for both unary parking faces
-- statement:
--   For a prepared bilateral parking arrangement and a collector chronology of three times the common period in slots, the theorem produces the two actual collector faces when the clip and slot widths satisfy the stated bounds. Their original bridges come from the same unary steps, and their retimed bridge unions agree with the old unions on the collar side of each seam.
-- source:
--   Lean project Theorems/RectangleTilingsBilateralMachineCollectorBridges.lean, lines 72–210. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local assembly (lines 194–204).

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Definitions.hex_e3.hex_bc.Def_RectangleTilingsBilateralMachineCollectorBridges
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bb.hex_55.Def_RectangleTilingsBilateralMachineUnaryParking
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Extend the actual bilateral machine's parked connectors to the
selected collector cells. Keep every literal original source and every
already compiled unary collar on its original clock. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open StraightMovieBridge
open scoped Classical

theorem ContinuousRectangleTilings.ProjectedArray.BilateralMachineUnaryParking.exists_uniform_collectorBridges {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) {M : ℕ+} {movie : Fin 4}
    (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {κ : Type} {start : ℤ} {H middle collar center leftWidth rightWidth leftBound rightBound : ℕ}
    {FL FR : Finset (Site 4)} {A : HalfOpenLatticeBox 3} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin minWidth slotNeed : ℕ}
    {T : MachineRecodingTiming M start H middle collar center}
    {S : LiteralMoviePorts M movie (start + (H : ℤ)) leftWidth leftBound true FL}
    {R : LiteralMoviePorts M movie (start + ((H + middle : ℕ) : ℤ)) rightWidth rightBound false FR}
    (plan : BilateralMachineUnaryParking (P := P) T S R A J obstacle gap margin minWidth slotNeed)
    (C : LiteralMovieChronology T.left.upper T.right.lower M),
    C.count = 3 * (M : ℕ) → (∀ k < C.count, minWidth + (M : ℕ) ≤ (C.cell k).width) →
    (∀ p j, j ≠ (S.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (S.orientedParkingClip p).footprint.upper j - (S.orientedParkingClip p).footprint.lower j) →
    (∀ p j, j ≠ (R.orientedParkingClip p).normal →
      (transverse : ℤ) ≤ (R.orientedParkingClip p).footprint.upper j - (R.orientedParkingClip p).footprint.lower j) →
    ∃ F : MachineCollectorFace (P := P) (minWidth := minWidth) S C plan.left.parked,
    ∃ B : MachineCollectorFace (P := P) (minWidth := minWidth) R C plan.right.parked,
      (0 < S.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) S A J obstacle T.left
        T.left.upper gap margin minWidth slotNeed,
        D.parking = plan.left ∧ (∀ p, F.original p = D.steps.X (univKey p)) ∧
        ((Finset.univ.biUnion fun p => (F.bridge p).cells).filter fun u => u movie < T.left.upper) =
          ((Finset.univ.biUnion fun p => (D.steps.Y p).cells).filter fun u => u movie < T.left.upper)) ∧
      (0 < R.count → ∃ D : LiteralMoviePorts.OrientedUnaryParkingPlan (P := P) R A J obstacle
        (T.right.movieOriented false) (T.right.movieOriented false).upper gap margin minWidth slotNeed,
        D.parking = plan.right ∧ (∀ p, B.original p = (D.steps.X (univKey p)).reflect 0) ∧
        ((Finset.univ.biUnion fun p => (B.bridge p).cells).filter fun u => T.right.lower ≤ u movie) =
          ((reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.steps.Y p).cells)).filter
            fun u => T.right.lower ≤ u movie)) := by sorry
