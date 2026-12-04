-- Prove2me | Definitions.hex_30.hex_be.Def_RectangleTilingsActualBankStockAtlas
-- name    : RectangleTilingsActualBankStockAtlas
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:52:01.250722+00:00
-- url     : https://prove2.me/theorems/30bea05d-aa74-5442-92d3-82de30f9bfa6
-- title:
--   RectangleTilingsActualBankStockAtlas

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
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_b9.hex_5c.Def_RectangleTilingsOutsideCellFromParkingPlan
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_85.hex_0d.Def_RectangleTilingsExactBankOccupancy
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Keep both literal short-side margins of every occupied parking slot
and tile its positive projected complement around the actual clip. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

def PeriodicMovieClip.BankInset {M : ℕ+} {movie : Fin 4} (X : PeriodicMovieClip M movie)
    (slot : HalfOpenLatticeBox 3) (slack : ℕ) : Prop :=
  ∀ j ≠ X.normal,
    slot.lower j + (slack : ℤ) ≤ X.footprint.lower j ∧
    X.footprint.upper j + (slack : ℤ) ≤ slot.upper j





namespace PreselectedTransverseLanes

open LiteralCohortTags
open scoped Classical



theorem exists_positiveFixedParkingBankAtlas_from_stock_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {τ κ ν : Type} {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
      {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side guard margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase B I J O side guard margin)
      (fat slack stockMinimum stockBound stockClearance : ℕ) (key : ν → τ)
      (source parked : ν → PeriodicMovieClip M movie)
      (occupied : ↥(I.product (Finset.univ : Finset (Fin 3))) → Option (PeriodicMovieClip M movie)),
    let slot := ↥(I.product (Finset.univ : Finset (Fin 3)))
    minimum ≤ side → minimum ≤ slack → fat ≤ margin → 0 < margin → 0 < guard → (M : ℕ) ∣ side →
    (∀ j, (minimum : ℤ) ≤ B.upper j - B.lower j) →
    minimum ≤ stockMinimum → minimum ≤ stockClearance →
    (∀ p, StationaryUnaryRod B (source p) stockMinimum stockBound stockClearance) →
    (∀ p, ∃ shift : Site 3, shift (source p).normal = 0 ∧
      (parked p).normal = (source p).normal ∧ (parked p).footprint = ((source p).translateFootprint shift).footprint) →
    (∀ p, (parked p).footprint.IsNestedIn (L.box (key p, (parked p).normal))) →
    (∀ p, (parked p).BankInset (L.box (key p, (parked p).normal)) slack) →
    (∀ s X, occupied s = some X → ∃ p, s.val = (key p, (parked p).normal) ∧ X = parked p) →
    ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (side + 2)
      (fun p => occupiedFootprint (occupied p)) (fun p : slot => p.val.2),
      E.box = fun p => L.box p.val := by
  obtain ⟨minimum, hMin, assemble⟩ := exists_positiveFixedParkingBankAtlas_three hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM τ κ ν mesh phase B I J O side guard margin L fat slack stockMinimum stockBound stockClearance
    key source parked occupied slot hSide hSlack hFat hMargin hGuard hPeriod hWide hStockMin hStockClear
    stock hShape hNest hInset hOccupied
  apply assemble M hM L fat slack occupied hSide hSlack hFat hMargin hGuard hPeriod hWide
  intro s X hX
  obtain ⟨p, hSlot, rfl⟩ := hOccupied s X hX
  obtain ⟨shift, hFix, hNormal, hMoved⟩ := hShape p
  have hLow : (parked p).footprint.lower (parked p).normal = (source p).footprint.lower (source p).normal := by
    rw [hNormal, hMoved]
    change shift (source p).normal + (source p).footprint.lower (source p).normal = _
    rw [hFix, zero_add]
  have hUp : (parked p).footprint.upper (parked p).normal = (source p).footprint.upper (source p).normal := by
    rw [hNormal, hMoved]
    change shift (source p).normal + (source p).footprint.upper (source p).normal = _
    rw [hFix, zero_add]
  have hSize (j : Fin 3) : (minimum : ℤ) ≤ (parked p).footprint.upper j - (parked p).footprint.lower j := by
    rw [hMoved]
    change (minimum : ℤ) ≤ shift j + (source p).footprint.upper j - (shift j + (source p).footprint.lower j)
    have hw := (Int.ofNat_le.mpr hStockMin).trans ((stock p).minWidth j)
    omega
  dsimp only
  rw [hSlot]
  refine ⟨rfl, hNest p, hSize, ?_, ?_, hInset p⟩
  · rw [hLow, hNormal]
    exact (stock p).normal.1.imp id ((Int.ofNat_le.mpr hStockClear).trans ·)
  · rw [hUp, hNormal]
    exact (stock p).normal.2.imp id ((Int.ofNat_le.mpr hStockClear).trans ·)

theorem exists_positiveFixedParkingBankAtlas_forExactKeys_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {τ κ ν : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
      {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side guard margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase B I J O side guard margin)
      (fat slack stockMinimum stockBound stockClearance : ℕ) (key : ν ↪ τ)
      (hKey : ∀ p, key p ∈ I) (source parked : ν → PeriodicMovieClip M movie),
    let slot := ↥(I.product (Finset.univ : Finset (Fin 3)))
    let address (p : ν) : slot := ⟨(key p, (parked p).normal), Finset.mem_product.mpr ⟨hKey p, Finset.mem_univ _⟩⟩
    minimum ≤ side → minimum ≤ slack → fat ≤ margin → 0 < margin → 0 < guard → (M : ℕ) ∣ side →
    (∀ j, (minimum : ℤ) ≤ B.upper j - B.lower j) →
    minimum ≤ stockMinimum → minimum ≤ stockClearance →
    (∀ p, StationaryUnaryRod B (source p) stockMinimum stockBound stockClearance) →
    (∀ p, ∃ shift : Site 3, shift (source p).normal = 0 ∧
      (parked p).normal = (source p).normal ∧ (parked p).footprint = ((source p).translateFootprint shift).footprint) →
    (∀ p, (parked p).footprint.IsNestedIn (L.box (key p, (parked p).normal))) →
    (∀ p, (parked p).BankInset (L.box (key p, (parked p).normal)) slack) →
    ∃ occupied : slot → Option (PeriodicMovieClip M movie),
      (∀ p, occupied (address p) = some (parked p)) ∧
      (∀ s X, occupied s = some X ↔ ∃ p, s = address p ∧ X = parked p) ∧
      Finset.univ.biUnion (fun s => occupiedFootprint (occupied s)) =
        Finset.univ.biUnion (fun p => (parked p).footprint.finsetCells) ∧
      ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (side + 2)
        (fun p => occupiedFootprint (occupied p)) (fun p : slot => p.val.2),
        E.box = fun p => L.box p.val := by
  obtain ⟨minimum, hMin, assemble⟩ := exists_positiveFixedParkingBankAtlas_from_stock_three hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM τ κ ν _ mesh phase B I J O side guard margin L fat slack stockMinimum stockBound stockClearance
    key hKey source parked slot address hSide hSlack hFat hMargin hGuard hPeriod hWide hStockMin hStockClear
    stock hShape hNest hInset
  obtain ⟨occupied, hRead, hOwned, hUnion⟩ := exists_exact_bankOccupancy key hKey parked
  refine ⟨occupied, hRead, ?_, hUnion, ?_⟩
  · intro s X
    refine ⟨hOwned s X, ?_⟩
    rintro ⟨p, rfl, rfl⟩
    exact hRead p
  · apply assemble M hM L fat slack stockMinimum stockBound stockClearance key source parked occupied
      hSide hSlack hFat hMargin hGuard hPeriod hWide hStockMin hStockClear stock hShape hNest hInset
    intro s X hX
    obtain ⟨p, hSlot, hRead⟩ := hOwned s X hX
    exact ⟨p, congrArg Subtype.val hSlot, hRead⟩

end PreselectedTransverseLanes

namespace FixedRunParking.UnaryParkingConnectors



end FixedRunParking.UnaryParkingConnectors

namespace ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan



end ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
end ContinuousRectangleTilings


