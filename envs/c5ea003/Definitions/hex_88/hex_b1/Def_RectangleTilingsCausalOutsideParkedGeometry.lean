-- Prove2me | Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
-- name    : RectangleTilingsCausalOutsideParkedGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:15:42.501737+00:00
-- url     : https://prove2.me/theorems/88b1e37a-dca0-5f58-88bd-398d9ccc5c75
-- title:
--   RectangleTilingsCausalOutsideParkedGeometry

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_3c.hex_c7.Def_RectangleTilingsActualOrdinaryMixedSourceGeometry
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit

/-! Retiming a parked clip preserves its normal interval, while its
actual selected bank box certifies the new transverse clearances. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings

structure OutsidePortGeometry {M : ℕ+} {movie : Fin 4}
    (A : HalfOpenLatticeBox 3) (clip : PeriodicMovieClip M movie)
    (cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ) : Prop where
  collector : CollectorOriginalGeometry A clip cutoff minimum pad rawBound rawBound sourceGuard
  rod : StationaryUnaryRod A clip rodMinimum rawBound rodClearance
  normal_width : (exteriorMinimum : ℤ) ≤ clip.footprint.upper clip.normal - clip.footprint.lower clip.normal
  normal_contact : clip.footprint.NormalContactWidth A clip.normal (pad + (M : ℕ))

theorem OutsidePortGeometry.transport {M : ℕ+} {movie : Fin 4}
    {A : HalfOpenLatticeBox 3} {clip parked : PeriodicMovieClip M movie}
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (G : OutsidePortGeometry A clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (shift : Site 3) (hFix : shift clip.normal = 0) (hNormal : parked.normal = clip.normal)
    (hShape : parked.footprint = (clip.translateFootprint shift).footprint)
    (hNest : parked.footprint.IsNestedIn A)
    (hTransverse : ∀ j ≠ parked.normal, A.lower j + (rodClearance : ℤ) ≤ parked.footprint.lower j ∧
      parked.footprint.upper j + (rodClearance : ℤ) ≤ A.upper j) :
    OutsidePortGeometry A parked cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  have hLow : parked.footprint.lower parked.normal = clip.footprint.lower clip.normal := by
    rw [hNormal, hShape]
    change shift clip.normal + clip.footprint.lower clip.normal = _
    rw [hFix, zero_add]
  have hUp : parked.footprint.upper parked.normal = clip.footprint.upper clip.normal := by
    rw [hNormal, hShape]
    change shift clip.normal + clip.footprint.upper clip.normal = _
    rw [hFix, zero_add]
  have hWidth (j : Fin 3) :
      parked.footprint.upper j - parked.footprint.lower j = clip.footprint.upper j - clip.footprint.lower j := by
    rw [hShape]
    change shift j + clip.footprint.upper j - (shift j + clip.footprint.lower j) = _
    omega
  refine ⟨G.collector.of_transverse_translate shift hFix hNormal hShape, ?_, ?_, ?_⟩
  · refine ⟨hNest, fun j => hWidth j ▸ G.rod.minWidth j, ?_, hTransverse, ?_, ?_⟩
    · intro j hj
      rw [hWidth]
      exact G.rod.maxWidth j (hNormal ▸ hj)
    · rw [hLow, hUp, hNormal]
      exact G.rod.normal
    · rw [hLow, hUp, hNormal]
      exact G.rod.nonspan
  · rw [hLow, hUp]
    exact G.normal_width
  · exact PeriodicMovieClip.normal_contact_of_transverse_translate
      ((pad + (M : ℕ) : ℕ) : ℤ) shift hFix hNormal hShape G.normal_contact

namespace ProjectedArray



namespace OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))



end OutsideCellBatch

namespace LiteralMoviePorts.OrientedUnaryParkingPlan



end LiteralMoviePorts.OrientedUnaryParkingPlan
end ProjectedArray
end ContinuousRectangleTilings


