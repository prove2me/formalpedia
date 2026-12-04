-- Prove2me | Definitions.hex_34.hex_0a.Def_RectangleTilingsTimedCapCollectorReadback
-- name    : RectangleTilingsTimedCapCollectorReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:03:19.647432+00:00
-- url     : https://prove2.me/theorems/340aa8d8-fccb-521c-86dc-bbb6b0f61d89
-- title:
--   RectangleTilingsTimedCapCollectorReadback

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_30.hex_89.Def_RectangleTilingsUnaryParkingWaitingSeed
import Definitions.hex_a8.hex_db.Def_RectangleTilingsBackwardUnaryParkingCharge
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual cap batch and its retimed parked clips retain their
original charge and their collector-facing time bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {base : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
    {F : FixedRunParking M movie base I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) F C hCount finish minWidth)



theorem timedCapCollector_reflectedRows
    (Y : ↥I → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (D.Y p).outgoing)
    (hOld : ((Finset.univ.biUnion fun p => (Y p).cells).filter fun u => u movie < finish) =
      ((Finset.univ.biUnion fun p => (D.Y p).cells).filter fun u => u movie < finish)) :
    let Q (p : ↥I) := (Y p).reflect 0
    let world := Finset.univ.biUnion fun p => (D.X p).cells ∪ (Y p).cells
    (∀ p, -finish ≤ (Q p).arrival ∧ (Q p).outgoing.footprint = (F.parked p.val).footprint) ∧
    ((Finset.univ.biUnion fun p => (Q p).cells).filter fun u => -finish ≤ u movie) =
      (reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.Y p).cells)).filter
        (fun u => -finish ≤ u movie) ∧
    reflectRegion movie 0 world =
      (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) ∪
      (Finset.univ.biUnion fun p => (Q p).cells) := by
  intro Q world
  have hNew : (Finset.univ.biUnion fun p => (Q p).cells) =
      reflectRegion movie 0 (Finset.univ.biUnion fun p => (Y p).cells) := by
    rw [reflectRegion_biUnion]
    exact Finset.biUnion_congr rfl (fun p _ => (Y p).reflect_cells 0)
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have he : (Y p).cut = (D.Y p).cut := by simp only [StraightMovieBridge.cut, hOut p]
    have hCut : (Y p).cut ≤ finish := he.trans_le ((D.afterCut p).trans_le (C.cell_bounds hk).2)
    refine ⟨by change -finish ≤ 0 - (Y p).cut; omega, ?_⟩
    change (Y p).outgoing.footprint = _
    rw [hOut p, D.Yfoot p]
  · rw [hNew]
    simpa only [zero_sub, ← reflectRegion_filter_before] using congrArg (reflectRegion movie 0) hOld
  · rw [hNew, reflectRegion_biUnion, reflectRegion_biUnion]
    ext u
    simp only [world, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and, reflectRegion_union,
      StraightMovieBridge.reflect_cells]
    exact exists_or

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors


