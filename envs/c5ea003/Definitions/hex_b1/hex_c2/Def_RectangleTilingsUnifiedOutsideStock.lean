-- Prove2me | Definitions.hex_b1.hex_c2.Def_RectangleTilingsUnifiedOutsideStock
-- name    : RectangleTilingsUnifiedOutsideStock
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:25:05.478837+00:00
-- url     : https://prove2.me/theorems/b1c2fab1-db0e-53b4-828a-a39a72eaaa32
-- title:
--   RectangleTilingsUnifiedOutsideStock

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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_69.hex_28.Def_RectangleTilingsActualPriorOrdinaryAtlas
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod

/-! One original stock certificate suffices for ordinary recoding, the
positive bank atlas, and the final machine collector. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings

theorem StationaryUnaryRod.weaken_thresholds
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    {minimum rawBound clearance minimum' rawBound' clearance' : ℕ}
    (X : StationaryUnaryRod A clip minimum rawBound clearance)
    (hm : minimum' ≤ minimum) (hb : rawBound ≤ rawBound') (hc : clearance' ≤ clearance) :
    StationaryUnaryRod A clip minimum' rawBound' clearance' := by
  have hClear : (clearance' : ℤ) ≤ clearance := Int.ofNat_le.mpr hc
  refine ⟨X.nested, fun j => (Int.ofNat_le.mpr hm).trans (X.minWidth j),
    fun j hj => (X.maxWidth j hj).trans (Int.ofNat_le.mpr hb), ?_, ?_, X.nonspan⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := X.transverse j hj
    exact ⟨by omega, by omega⟩
  · exact ⟨X.normal.1.imp id hClear.trans, X.normal.2.imp id hClear.trans⟩

theorem OutsidePortGeometry.weaken_thresholds
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum
      minimum' pad' rawBound' sourceGuard' rodMinimum' rodClearance' exteriorMinimum' : ℕ}
    (X : OutsidePortGeometry A clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hMin : minimum' ≤ minimum) (hPad : pad' ≤ pad) (hRaw : rawBound ≤ rawBound')
    (hGuard : sourceGuard' ≤ sourceGuard) (hRod : rodMinimum' ≤ rodMinimum)
    (hRodC : rodClearance' ≤ rodClearance) (hExterior : exteriorMinimum' ≤ exteriorMinimum) :
    OutsidePortGeometry A clip cutoff minimum' pad' rawBound' sourceGuard' rodMinimum' rodClearance' exteriorMinimum' := by
  have hWall : ((max cutoff (pad' + (M : ℕ)) : ℕ) : ℤ) ≤ ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (max_le_max_left _ (Nat.add_le_add_right hPad _))
  refine ⟨⟨X.collector.normal_positive, ?_,
    ⟨X.collector.normal_walls.1.imp id hWall.trans, X.collector.normal_walls.2.imp id hWall.trans⟩,
    X.collector.far.imp ((Int.ofNat_le.mpr hGuard).trans) ((Int.ofNat_le.mpr hGuard).trans)⟩,
    X.rod.weaken_thresholds hRod hRaw hRodC, (Int.ofNat_le.mpr hExterior).trans X.normal_width, ?_⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := X.collector.short_widths j hj
    exact ⟨(Int.ofNat_le.mpr (max_le_max_left _ hMin)).trans hl,
      hu.trans (Int.ofNat_le.mpr (min_le_min hRaw hRaw))⟩
  · intro h
    exact (Int.ofNat_le.mpr (Nat.add_le_add_right hPad _)).trans (X.normal_contact h)

namespace ProjectedArray.PriorBankStock

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  {L : PreselectedTransverseLanes mesh phase A I J obs side gap margin}
  {slack cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
  {physical : Finset (Site 3)}
  (X : PriorBankStock L slack (fun (c : PeriodicMovieClip M movie) => OutsidePortGeometry A c cutoff minimum pad rawBound sourceGuard
    rodMinimum rodClearance exteriorMinimum) physical)





end ProjectedArray.PriorBankStock
end ContinuousRectangleTilings


