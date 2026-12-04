-- Prove2me | solution 1 for ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan.positive_withBankRecodingRegistry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:20:48.619462+00:00
-- url     : https://prove2.me/submissions/6581a948-d505-4d6c-802e-d519cbb5becb

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_87.hex_51.Def_RectangleTilingsOrdinaryRecodingRegistry
import Definitions.hex_e8.hex_6c.Def_RectangleTilingsPositiveOrdinaryBankRegistry
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_4d.hex_ee.Def_RectangleTilingsOrientedUnaryParkingPlan
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_e4.hex_e1.Def_RectangleTilingsOrdinaryEventParkingChronology
import Definitions.hex_79.hex_96.Def_RectangleTilingsOrdinaryBankRecodingPlan
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_09.hex_62.Def_RectangleTilingsActualCapStartupContracts

/-! Register the unchanged active native columns, actual stored array
footprints and earlier parked rods under distinct literal keys. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {ι σ : Type} {M : ℕ+} {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

namespace OrdinaryRecodingRegistry







theorem active_subset (nativeKeys : Finset ι) (held : ArrayBoundary P movie scale) (fixed : Finset σ) :
    active nativeKeys held σ ⊆ keys nativeKeys held fixed := by
  intro p hp
  rcases p with p | (p | p)
  · exact Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mp hp)
  · exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
      (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp)))
  · exact (Finset.notMem_empty p (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp))).elim

theorem active_card (nativeKeys : Finset ι) (held : ArrayBoundary P movie scale) :
    (active nativeKeys held σ).card = nativeKeys.card + held.carriers.card := by
  simp [active]

theorem active_read (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
    (held : ArrayBoundary P movie scale) (clip : σ → PeriodicMovieClip M movie) :
    (active nativeKeys held σ).biUnion (fun p => (box native held clip p).finsetCells) =
      (nativeKeys.biUnion (fun p => (native p).finsetCells)) ∪ held.footprintSupport := by
  ext x
  simp only [active, box, ArrayBoundary.footprintSupport, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p | (p | p), hp, hx⟩
    · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hx⟩
    · exact Or.inr ⟨p, Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp), hx⟩
    · exact (Finset.notMem_empty p (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hp))).elim
  · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
    · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hx⟩
    · exact ⟨.inr (.inl p), Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hp), hx⟩

theorem fixed_registered (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
    (held : ArrayBoundary P movie scale) (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie)
    (p : σ) (hp : p ∈ fixed) :
    Sum.inr (Sum.inr p) ∈ keys nativeKeys held fixed ∧
      box native held clip (Sum.inr (Sum.inr p)) = (clip p).footprint :=
  ⟨Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hp), rfl⟩

theorem active_pairwise (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
    (held : ArrayBoundary P movie scale) (clip : σ → PeriodicMovieClip M movie) (gap : ℤ)
    (hNative : (nativeKeys : Set ι).Pairwise fun p q => (native p).SeparatedBy (native q) gap)
    (hHeld : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (arrayFootprint movie (held.atom p) scale).SeparatedBy
      (arrayFootprint movie (held.atom q) scale) gap)
    (hCross : ∀ p ∈ nativeKeys, ∀ q ∈ held.carriers, (native p).SeparatedBy (arrayFootprint movie (held.atom q) scale) gap) :
    ((active nativeKeys held σ : Finset _) : Set _).Pairwise fun p q => (box native held clip p).SeparatedBy (box native held clip q) gap := by
  rintro (p | (p | p)) hp (q | (q | q)) hq hn
  all_goals change _ ∈ active nativeKeys held σ at hp hq
  all_goals simp only [active, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp hq
  all_goals try exact (Finset.notMem_empty _ hp).elim
  all_goals try exact (Finset.notMem_empty _ hq).elim
  · exact hNative hp hq (fun he => hn (congrArg Sum.inl he))
  · exact hCross p hp q hq
  · exact (hCross q hq p hp).symm
  · exact hHeld hp hq (fun he => hn (congrArg (fun t => Sum.inr (Sum.inl t)) he))

end OrdinaryRecodingRegistry
end ContinuousRectangleTilings.ProjectedArray

end

/-! Invoke the stationary-aware unary collar on the active native, array,
and previously parked footprints of an ordinary event. -/
set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open LiteralMoviePorts
open scoped Classical



namespace LiteralMoviePorts.OrientedUnaryParkingPlan

variable {τ κ ι σ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {B : HalfOpenLatticeBox 3} {keys : Finset τ}
  {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase B keys J O side gap margin)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {minWidth slotNeed scale : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T B J O W W.upper gap margin minWidth slotNeed)
  (key : Fin T.count → τ) (hKey : ∀ p, key p ∈ keys)
  (hDest : ∀ p, (Q.parking.parked p).footprint.IsNestedIn (L.box (key p, (T.orientedParkingClip p).normal)))
  (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
  (held : ArrayBoundary P movie scale) (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie)
  (before : σ → τ)
  (hNative : ∀ q ∈ nativeKeys, ∃ j ∈ J, (native q).IsNestedIn (O j))
  (hHeld : ∀ q ∈ held.carriers, ∃ j ∈ J, (arrayFootprint movie (held.atom q) scale).IsNestedIn (O j))
  (hFixed : ∀ q ∈ fixed, before q ∈ keys ∧
    (clip q).footprint.IsNestedIn (L.box (before q, (clip q).normal)))
  (hCausal : ∀ p q, q ∈ fixed → before q ≠ key p)

include L key hKey hDest before hNative hHeld hFixed hCausal in
 theorem positive_withBankRecodingRegistry_p2mProof_e81799e0fa46
    {minimumPort minimumPhysical rodMinimum rawBound pad clearance separation physicalBound nativeCount sourceCount
      nativeGuard sourceGap room : ℕ}
    (fill : ActualCapPositiveParkingCompilerWithFixed P M movie minimumPort minimumPhysical rodMinimum rawBound
      minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room)
    (residue : Site 3) (hMargin : clearance ≤ margin) (hGap : sourceGap ≤ gap)
    (hCount : T.count + fixed.card ≤ sourceCount) (hNativeCount : nativeKeys.card + held.carriers.card ≤ nativeCount)
    (hRod : ∀ p, StationaryUnaryRod B (T.orientedParkingClip p) rodMinimum rawBound clearance)
    (hContact : ∀ p, let X := T.orientedParkingClip p
      (X.footprint.lower X.normal = B.lower X.normal ∨ X.footprint.upper X.normal = B.upper X.normal) →
        ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal)
    (hWidth : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (minimumPort : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hSourcePair : Pairwise fun p q => (T.orientedParkingClip p).footprint.SeparatedBy
      (T.orientedParkingClip q).footprint (separation : ℤ))
    (hSourceNative : ∀ p q, q ∈ nativeKeys →
      (T.orientedParkingClip p).footprint.SeparatedBy (native q) (sourceGap : ℤ))
    (hSourceHeld : ∀ p q, q ∈ held.carriers →
      (T.orientedParkingClip p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) scale) (sourceGap : ℤ))
    (hSourceFixed : ∀ p q, q ∈ fixed →
      (T.orientedParkingClip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedRod : ∀ q ∈ fixed, StationaryUnaryRod B (clip q) rodMinimum rawBound clearance)
    (hFixedContact : ∀ q ∈ fixed, let X := clip q
      (X.footprint.lower X.normal = B.lower X.normal ∨ X.footprint.upper X.normal = B.upper X.normal) →
        ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal)
    (hFixedPair : (fixed : Set σ).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedNative : ∀ p ∈ fixed, ∀ q ∈ nativeKeys, (clip p).footprint.SeparatedBy (native q) (sourceGap : ℤ))
    (hFixedHeld : ∀ p ∈ fixed, ∀ q ∈ held.carriers,
      (clip p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) scale) (sourceGap : ℤ))
    (hHeight : (M : ℕ) ≤ Q.chronology.height) (hHeldHeight : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hRoom : ∀ j, (room : ℤ) ≤ B.upper j - B.lower j)
    (activeGeom : OrdinaryRecodingActiveGeometry B nativeKeys native held minimumPhysical physicalBound nativeGuard) :
    let physical := nativeKeys.biUnion (fun q => (native q).finsetCells)
    let prior := fixed.biUnion (fun q => (clip q).footprint.finsetCells)
    finiteRegionCharge (deleteAxisPalette P movie) (B.finsetCells \ ((physical ∪ prior) ∪ held.footprintSupport)) = 0 →
      PositiveArrayStage B.finsetCells held held
        (extrudedRegion movie W.lower Q.chronology.height (physical ∪ prior) ∪
          Q.steps.literalBridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper))
        W.lower Q.chronology.height := by
  intro physical prior hZero
  let R := Q.withBankRecodingRegistry L key hKey hDest nativeKeys native held fixed clip before
    hNative hHeld hFixed hCausal
  let active := OrdinaryRecodingRegistry.active nativeKeys held σ
  let box := OrdinaryRecodingRegistry.box native held clip
  have hCount' : (Finset.univ : Finset (Fin T.count)).card + fixed.card ≤ sourceCount := by simpa using hCount
  have hActiveCount : active.card ≤ nativeCount := by rwa [OrdinaryRecodingRegistry.active_card]
  have hSource (p : Fin T.count) (q : ι ⊕ (ArrayCarrier P ⊕ σ))
      (hq : q ∈ OrdinaryRecodingRegistry.keys nativeKeys held fixed) :
      (T.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ) := by
    rcases q with q | (q | q)
    · exact hSourceNative p q (Finset.inl_mem_disjSum.mp hq)
    · exact hSourceHeld p q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
    · exact hSourceFixed p q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
  have hFixedActive (p : σ) (hp : p ∈ fixed) (q : ι ⊕ (ArrayCarrier P ⊕ σ)) (hq : q ∈ active) :
      (clip p).footprint.SeparatedBy (box q) (sourceGap : ℤ) := by
    rcases q with q | (q | q)
    · exact hFixedNative p hp q (Finset.inl_mem_disjSum.mp hq)
    · exact hFixedHeld p hp q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
    · exact (Finset.notMem_empty q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))).elim
  have hNest (q : ι ⊕ (ArrayCarrier P ⊕ σ)) (hq : q ∈ active) : (box q).IsNestedIn B := by
    rcases q with q | (q | q)
    · exact activeGeom.nativeNest q (Finset.inl_mem_disjSum.mp hq)
    · exact activeGeom.heldNest q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
    · exact (Finset.notMem_empty q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))).elim
  have hSize (q : ι ⊕ (ArrayCarrier P ⊕ σ)) (hq : q ∈ active) (j : Fin 3) :
      (minimumPhysical : ℤ) ≤ (box q).upper j - (box q).lower j ∧
        (box q).upper j - (box q).lower j ≤ (physicalBound : ℤ) := by
    rcases q with q | (q | q)
    · exact activeGeom.nativeWidth q (Finset.inl_mem_disjSum.mp hq) j
    · exact activeGeom.heldWidth q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq)) j
    · exact (Finset.notMem_empty q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))).elim
  have hWall (q : ι ⊕ (ArrayCarrier P ⊕ σ)) (hq : q ∈ active) (j : Fin 3) :
      ((box q).lower j = B.lower j ∨ (nativeGuard : ℤ) ≤ (box q).lower j - B.lower j) ∧
        ((box q).upper j = B.upper j ∨ (nativeGuard : ℤ) ≤ B.upper j - (box q).upper j) := by
    rcases q with q | (q | q)
    · exact activeGeom.nativeWalls q (Finset.inl_mem_disjSum.mp hq) j
    · obtain ⟨hLo, hHi⟩ := activeGeom.heldWalls q
        (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq)) j
      have hl : (box (.inr (.inl q))).lower j = (arrayFootprint movie (held.atom q) scale).lower j := rfl
      have hu : (box (.inr (.inl q))).upper j = (arrayFootprint movie (held.atom q) scale).upper j := rfl
      rw [hl, hu]
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · exact (Finset.notMem_empty q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))).elim
  have hRead : active.biUnion (fun q => (box q).finsetCells) = physical ∪ held.footprintSupport :=
    OrdinaryRecodingRegistry.active_read nativeKeys native held clip
  have hDis : Disjoint physical held.footprintSupport := by
    apply Finset.disjoint_left.mpr
    intro u hu hh
    obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hh
    exact Finset.disjoint_left.mp ((activeGeom.cross q hq p hp).disjoint_finsetCells
      (Int.natCast_nonneg nativeGuard)) hqu hpu
  exact fill R.parking R.chronology R.count R.steps residue active physical held fixed clip
    (fun p => .inr (.inr p)) hMargin hGap hCount' hActiveCount
    (OrdinaryRecodingRegistry.active_subset nativeKeys held fixed)
    (fun p _ => hRod p) (fun p _ => hContact p) (fun p _ => hWidth p)
    (fun p _ q _ hn => hSourcePair hn) (fun p _ => hSource p)
    hFixedRod hFixedContact (fun p hp => OrdinaryRecodingRegistry.fixed_registered nativeKeys native held fixed clip p hp)
    hFixedPair hFixedActive R.slot_width hHeight hHeldHeight hRoom hNest hSize hWall
    (OrdinaryRecodingRegistry.active_pairwise nativeKeys native held clip _ activeGeom.nativePair activeGeom.heldPair activeGeom.cross)
    hRead hDis hZero

end LiteralMoviePorts.OrientedUnaryParkingPlan
end ContinuousRectangleTilings.ProjectedArray

end

theorem solution : type_of% @ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan.positive_withBankRecodingRegistry_p2mProof_e81799e0fa46 := @ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan.positive_withBankRecodingRegistry_p2mProof_e81799e0fa46
