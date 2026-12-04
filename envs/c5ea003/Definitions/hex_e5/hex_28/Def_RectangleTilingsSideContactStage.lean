-- Prove2me | Definitions.hex_e5.hex_28.Def_RectangleTilingsSideContactStage
-- name    : RectangleTilingsSideContactStage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:42:58.531757+00:00
-- url     : https://prove2.me/theorems/e528e129-384d-5402-9b0f-873a1a3c7a26
-- title:
--   RectangleTilingsSideContactStage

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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
import Definitions.hex_8b.hex_3a.Def_RectangleTilingsSideContactCarriers
import Definitions.hex_aa.hex_f1.Def_RectangleTilingsVariableSidePortEmission
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
import Definitions.hex_eb.hex_01.Def_RectangleTilingsSidePortEmission
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A simultaneous positive stage for fully clipped physical events. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours

theorem BottomPortClearance.mono {ι : Type} {C c : ℕ} {B : HalfOpenLatticeBox 2}
    {T : Finset ι} {F : ι → HalfOpenLatticeBox 2}
    (h : BottomPortClearance C B T F) (hc : c ≤ C) : BottomPortClearance c B T F := by
  have hcast : (c : ℤ) ≤ C := Int.ofNat_le.mpr hc
  refine ⟨fun j => hcast.trans (h.baseThick j), h.nested, ?_, ?_, ?_, ?_⟩
  · exact fun p hp j => hcast.trans (h.portThick p hp j)
  · exact fun p hp j => (h.lowerGap p hp j).imp id hcast.trans
  · exact fun p hp j => (h.upperGap p hp j).imp id hcast.trans
  · intro p hp q hq hne
    exact (h.separated p hp q hq hne).lower_gap (mul_le_mul_of_nonneg_left hcast (by norm_num))

/-- Absorb one whole cluster at its scheduled literal interval. Its
incoming parked squares do not move. The newly emitted state records
each actual whole dense carrier, including all corner contacts. -/
theorem TwoAxisCondition.exists_sideContactStage_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (T : Finset ι)
      (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ) (depth : ι → ℕ)
      (a K padding buffer : ℕ) (ha : 0 < a) (hK : 0 < K) (passive : Boundary a) (G : ℤ),
      (M : ℕ) ∣ K → C ≤ buffer → buffer ≤ a → C ≤ padding → T.Nonempty → Nat.ModEq (M : ℕ) a 1 →
      BottomPortClearance buffer B passive.anchors (square a) →
      (∀ x ∈ passive.anchors, passive.height x ≤ padding) →
      (∀ j, 2 * ((a * K : ℕ) : ℤ) + 2 * (buffer : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ T, (F p).IsNestedIn B) →
      (∀ p ∈ T, ∀ j, ∃ n : ℕ, n ≤ K ∧ (F p).upper j - (F p).lower j = ((a * n : ℕ) : ℤ)) →
      (∀ p ∈ T, ∀ j, (F p).lower j = B.lower j ∨ (buffer : ℤ) ≤ (F p).lower j - B.lower j) →
      (∀ p ∈ T, ∀ j, (F p).upper j = B.upper j ∨ (buffer : ℤ) ≤ B.upper j - (F p).upper j) →
      6 * (buffer : ℤ) + 2 * ((a * K : ℕ) : ℤ) ≤ G →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → sourceWindowsClear G
        (tailPrismBox (level p) (depth p) (F p)) (tailPrismBox (level q) (depth q) (F q))) →
      (∀ p ∈ T, ∀ x ∈ passive.anchors,
        (F p).SeparatedBy (square a x) (6 * (buffer : ℤ) + ((a * K : ℕ) : ℤ))) →
      let hull := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) T
      let abs := sidePortAbsorptionInterval M padding hull
      (hull.width : ℤ) < G →
      ∃ (origin : ι → Site 2) (front : ι → ℕ) (active : Boundary a)
        (hCross : Disjoint passive.footprints active.footprints),
        let size : Box 2 := fun _ => ⟨K, hK⟩
        let A p := macroGridBox (origin p) a size
        let packet p := sidePortCarrierBoundary (origin p) a ha size (F p).finsetCells (front p) (depth p)
        let output := passive.append active hCross
        let holes := absoluteSidePortHoles T F level depth
        BottomPortClearance buffer B (T.disjSum passive.anchors) (Sum.elim A (square a)) ∧
        (∀ p ∈ T, ∀ j, (F p).lower j - (A p).lower j ≤ ((a * K : ℕ) : ℤ) ∧
          (A p).upper j - (F p).upper j ≤ ((a * K : ℕ) : ℤ)) ∧
        abs.lower ≡ 0 [ZMOD ((M : ℕ) : ℤ)] ∧ (M : ℕ) ∣ abs.width ∧
        (∀ p ∈ T, abs.lower + (front p : ℤ) = level p ∧
          padding ≤ front p ∧ front p + depth p + padding ≤ abs.width) ∧
        active.anchors = T.biUnion (fun p => (packet p).anchors) ∧
        (∀ p ∈ T, ∀ x ∈ (packet p).anchors, active.height x = (packet p).height x) ∧
        PositiveBoundaryStage P B.finsetCells passive output holes abs.lower abs.width ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) =
          Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (passive.inventory M)) +
            finiteRegionCharge P holes := by
  obtain ⟨C, hC, hEmit⟩ := hP.exists_variableSidePortBoundaryStage_with_packets_three M hM
  refine ⟨C, hC, ?_⟩
  intro ι B T F level depth a K padding buffer ha hK passive G hKd hCb hCa hPad hNonempty hPhase hPass
    hLevels hB hNest hCount hLo hHi hG hSep hSparse
  dsimp only
  intro hRange
  have hSep' (p : ι) (hp : p ∈ T) (q : ι) (hq : q ∈ T) (hne : p ≠ q) :
      (F p).SeparatedBy (F q) (6 * (buffer : ℤ) + 2 * ((a * K : ℕ) : ℤ)) := by
    have h : (F p).SeparatedBy (F q) G :=
      sidePort_horizontalClear_of_cluster T F level depth hp hq G hRange (hSep p hp q hq hne)
    exact h.lower_gap hG
  obtain ⟨origin, lo, hi, hClear, hlo, hhi, hShape, hWidths, hReach⟩ :=
    exists_sideContactCarriers B T F a K buffer ha hK passive hCa hPass hB hNest hCount hLo hHi hSep' hSparse
  let size : Box 2 := fun _ => ⟨K, hK⟩
  let A (p : ι) := macroGridBox (origin p) a size
  let physical (p : ι) := (regularBoxEnclosure (A p) a (lo p) (hi p)).finsetCells
  let hull := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) T
  let abs := sidePortAbsorptionInterval M padding hull
  obtain ⟨hSd, hHd, _, front, hTimes⟩ := sidePortAbsorptionInterval_spec M padding T level depth
  have hSPhase : abs.lower ≡ 0 [ZMOD ((M : ℕ) : ℤ)] := Int.modEq_zero_iff_dvd.mpr hSd
  have hH : padding ≤ abs.width := by
    obtain ⟨p, hp⟩ := hNonempty
    exact (Nat.le_add_left _ _).trans (hTimes p hp).2.2
  have hFits : passive.Fits B.finsetCells abs.width := fun x hx =>
    ⟨(hLevels x hx).trans hH, (hPass.nested x hx).finsetCells_subset⟩
  have hD (p : ι) (hp : p ∈ T) : ∃ j, ((M : ℕ) : ℤ) ∣ (A p).upper j - (A p).lower j := by
    refine ⟨0, ?_⟩
    rw [hWidths p hp 0]
    exact_mod_cast dvd_mul_of_dvd_right hKd a
  obtain ⟨active, hCross, _, _, _, hStage, _, hCharge, hAnchors, hTypes⟩ :=
    hEmit B T origin (fun _ => size) lo hi depth a ha passive abs.lower front abs.width (hClear.mono hCb) hlo hhi hD
      (fun p hp => (Nat.le_add_right _ _).trans (hTimes p hp).2.2)
      (fun p hp => Or.inr (hPad.trans (hTimes p hp).2.1)) (hPad.trans hH) hHd hFits hPhase hSPhase
  let packedPacket (p : ι) := sidePortCarrierBoundary (origin p) a ha size (physical p) (front p) (depth p)
  let packet (p : ι) := sidePortCarrierBoundary (origin p) a ha size (F p).finsetCells (front p) (depth p)
  have hPack (p : ι) (hp : p ∈ T) : physical p = (F p).finsetCells :=
    congrArg HalfOpenLatticeBox.finsetCells (hShape p hp)
  have hPacket (p : ι) (hp : p ∈ T) : packedPacket p = packet p := by
    dsimp only [packedPacket, packet]
    rw [hPack p hp]
  let relativeHoles := T.biUnion (fun p => tailPrismCells (abs.lower + (front p : ℤ)) (depth p) (physical p))
  let holes := absoluteSidePortHoles T F level depth
  have hEq : relativeHoles = holes := by
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [(hTimes p hp).1, hPack p hp]
  let output := passive.append active hCross
  change PositiveBoundaryStage P B.finsetCells passive output relativeHoles abs.lower abs.width at hStage
  change Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (output.inventory M)) =
    Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (passive.inventory M)) +
      finiteRegionCharge P relativeHoles at hCharge
  rw [hEq] at hStage hCharge
  refine ⟨origin, front, active, hCross, hClear, hReach, hSPhase, hHd, hTimes, ?_, ?_, hStage, hCharge⟩
  · change active.anchors = T.biUnion (fun p => (packedPacket p).anchors) at hAnchors
    rw [hAnchors]
    exact Finset.biUnion_congr rfl (fun p hp => congrArg Boundary.anchors (hPacket p hp))
  · intro p hp x hx
    change x ∈ (packet p).anchors at hx
    change active.height x = (packet p).height x
    rw [← hPacket p hp] at hx ⊢
    exact hTypes p hp x hx

end ContinuousRectangleTilings


