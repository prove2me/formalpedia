-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_realizedNativePhaseOutlets_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:53:27.75182+00:00
-- url     : https://prove2.me/submissions/74923c33-9d6b-4227-a0fb-6a499d976818

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_39.hex_0a.Def_RectangleTilingsInsetNativeCornerWindows
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_40.hex_2a.Def_RectangleTilingsBilateralCapNodes
import Definitions.hex_99.hex_ba.Def_RectangleTilingsBoundaryReceiverTemplates
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_07.hex_61.Def_RectangleTilingsPhysicalWindowOutlet
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_b0.Def_RectangleTilingsMarkedNativeEscapes
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_f7.hex_d7.Thm_ContinuousRectangleTilings_RawWholeFingerGeometry_exists_selectedNativeFullPhaseEnclosures
import Theorems.hex_84.hex_0d.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_selectedInsetNativeOutlets_three

/-!
# Positive strips from a lower-dimensional tiling

A tiling of a transverse rectangle by the projected palette lifts
through any literal first-coordinate interval divisible by every
selected original first side.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings















theorem tailPrismBox_tailLatticeBox {n : ℕ} (a : ℤ) (L : ℕ)
    (B : HalfOpenLatticeBox (n + 1)) :
    tailPrismBox a L (tailLatticeBox B) = B.axisSlab 0 a (a + (L : ℤ)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [tailPrismBox, tailLatticeBox, HalfOpenLatticeBox.axisSlab, Fin.succ_ne_zero]







end ContinuousRectangleTilings

/-! Literal cap intersections of selected whole stationary fingers. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

variable {κ : Type} {mesh bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)

include G

theorem RawWholeFingerGeometry.source_height_cast (i : κ) :
    (nativeRoomHeight room i : ℤ) = (room i).upper 0 - (room i).lower 0 :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (G.inside i 0).2.1)









end ContinuousRectangleTilings

end

/-! Emit through a fixed-size window strictly inside the lateral walls.
The marked corner cell stays literal; only its selected subwindow is inset. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours











theorem nativeCapInsetCornerBase_margins (E : HalfOpenLatticeBox 2) (side pad : ℕ)
    (corner : Fin 2 → Bool) (hWidth : ∀ j, ((side + 2 * pad : ℕ) : ℤ) ≤ E.upper j - E.lower j) :
    ∀ j, E.lower j + (pad : ℤ) ≤ (nativeCapInsetCornerBase E side pad corner).lower j ∧
      (nativeCapInsetCornerBase E side pad corner).upper j + (pad : ℤ) ≤ E.upper j := by
  intro j
  have hw := hWidth j
  cases hc : corner j <;>
    simp only [nativeCapInsetCornerBase, nativeCapInsetCornerAnchor, square, hc,
      Bool.false_eq_true, if_false, if_true] <;> push_cast at hw <;> omega

theorem nativeCapInsetCornerBase_nested_core (A B E : HalfOpenLatticeBox 2) (side pad : ℕ)
    (corner : Fin 2 → Bool) (hE : E.IsNestedIn A)
    (hCore : ∀ j, B.lower j - A.lower j ≤ (pad : ℤ) ∧ A.upper j - B.upper j ≤ (pad : ℤ))
    (hWidth : ∀ j, ((side + 2 * pad : ℕ) : ℤ) ≤ E.upper j - E.lower j) :
    (nativeCapInsetCornerBase E side pad corner).IsNestedIn B := by
  intro j
  have hm := nativeCapInsetCornerBase_margins E side pad corner hWidth j
  have hc := hCore j
  have he := hE j
  have hs : (0 : ℤ) ≤ side := Int.natCast_nonneg _
  change B.lower j ≤ nativeCapInsetCornerAnchor E side pad corner j ∧
    nativeCapInsetCornerAnchor E side pad corner j ≤ nativeCapInsetCornerAnchor E side pad corner j + side ∧
    nativeCapInsetCornerAnchor E side pad corner j + side ≤ B.upper j
  change E.lower j + (pad : ℤ) ≤ nativeCapInsetCornerAnchor E side pad corner j ∧
    nativeCapInsetCornerAnchor E side pad corner j + side + (pad : ℤ) ≤ E.upper j at hm
  omega

end ContinuousRectangleTilings

end

/-! Choose and tile the full native regions, keeping their original
physical holes and their actual inward packet faces. -/

set_option autoImplicit false
set_option maxHeartbeats 5600000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem TwoAxisCondition.exists_realizedNativePhaseOutlets_three_p2mProof_4192c58f55a3
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
      ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ bound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ packetGap outputHeight receiverPad : ℕ, clear ≤ packetGap → a * M + packetGap ≤ outputHeight →
      let depth := a * M + packetGap
      let side := 2 * depth + 2 * packetGap + K * (a * M + M + packetGap)
      let outerSide := side + 2 * receiverPad
      ∀ (firstMesh : ℕ+), fat ≤ (firstMesh : ℕ) → clear ≤ (firstMesh : ℕ) → depth ≤ (firstMesh : ℕ) →
      ∀ {κ ι : Type} [Fintype κ] {A : HalfOpenLatticeBox 3}
        {physical room : κ → HalfOpenLatticeBox 3} {capDepth period : ℕ} {lo hi phase : ℤ}
        (G : RawWholeFingerGeometry firstMesh bound capDepth A physical room lo hi phase period)
        {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
        {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
          (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse A) lo hi phase
          N rodCount firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin length q y level spineY),
      (firstMesh : ℕ) ≤ gap → (firstMesh : ℕ) ≤ margin → (∀ i, y i + 2 * (firstMesh : ℤ) ≤ A.upper 2) →
      (∀ i j, (minimum : ℤ) ≤ (physical i).upper j - (physical i).lower j ∧
        (physical i).upper j - (physical i).lower j ≤ (bound : ℤ)) →
      ∀ (B : HalfOpenLatticeBox 2) (lateralPhase : Site 3) (fine pad rim : ℕ) (reflected : κ → Bool),
      0 < fine → fine ≤ pad → 2 * fine ≤ rim → outerSide ≤ pad → fat ≤ pad →
      (∀ j, B.lower j - A.lower j.succ ≤ (receiverPad : ℤ) ∧ A.upper j.succ - B.upper j ≤ (receiverPad : ℤ)) →
      let H := wholeNativeEnclosure firstMesh room q y
      let expansion := 3 * (wholeFingerExpansion firstMesh capDepth : ℤ) +
        RodTerminalEscapes.radius N rodCount firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin
      let total := expansion + ((pad + fine : ℕ) : ℤ)
      let D₁ : ℤ := (PrivateColumnPlacement.lookupWidth N (N + rodCount) firstMesh
        (wholeFingerWidth bound firstMesh capDepth) firstMesh gap : ℤ) + margin
      let D₂ : ℤ := reach N firstMesh firstMesh firstMesh gap
      2 * (D₁ + D₂) < (pad : ℤ) →
      (∀ j ≠ (0 : Fin 3), (bound : ℤ) + 2 * expansion < A.upper j - A.lower j) →
      (∀ i j, j ≠ (0 : Fin 3) →
        ((physical i).lower j = A.lower j ∨ total + (rim : ℤ) ≤ (physical i).lower j - A.lower j) ∧
        ((physical i).upper j = A.upper j ∨ total + (rim : ℤ) ≤ A.upper j - (physical i).upper j)) →
      ∃ (E : κ → HalfOpenLatticeBox 3) (window : κ → HalfOpenLatticeBox 2)
        (X : ∀ i, ExteriorReceiver P M a K packetGap (E i)),
        (∀ i, (physical i).IsNestedIn (E i) ∧ (E i).IsNestedIn A) ∧
        (∀ i, (E i).lower 0 = (room i).lower 0 ∧ (E i).upper 0 = (room i).upper 0) ∧
        (∀ i j, (physical i).lower j - (E i).lower j ≤ total ∧ (E i).upper j - (physical i).upper j ≤ total) ∧
        (∀ i (j : Fin 2), (outerSide : ℤ) ≤ (E i).upper j.succ - (E i).lower j.succ) ∧
        (∀ i (j : Fin 2), let k := j.succ
          ((E i).lower k = A.lower k ∨ (rim : ℤ) ≤ (E i).lower k - A.lower k) ∧
          ((E i).upper k = A.upper k ∨ (rim : ℤ) ≤ A.upper k - (E i).upper k) ∧
          (E i).lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) fine ∧
          (E i).upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) fine) ∧
        (∀ i, (window i).IsNestedIn B ∧ (window i).IsNestedIn (tailLatticeBox (E i)) ∧
          (∀ j, (window i).upper j - (window i).lower j = (side : ℤ)) ∧
          (∀ j : Fin 2, (window i).lower j ≤ (X i).frame.frame.box.lower j.succ ∧
            (X i).frame.frame.box.upper j.succ ≤ (window i).upper j)) ∧
        (∀ i, (X i).axis = 0 ∧ (X i).reflected = reflected i ∧ (X i).height = outputHeight ∧
          FiniteRegionTiling P (((E i).finsetCells \ (physical i).finsetCells) ∪ (X i).output)) := by
  obtain ⟨D, hD, init⟩ := hP.exists_selectedInsetNativeOutlets_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, init⟩ := init M hM hDM
  refine ⟨minimum, hMin, fun a ha haM bound => ?_⟩
  obtain ⟨K, fat, clear, hFat, hClear, fill⟩ := init a ha haM bound
  refine ⟨K, fat, clear, hFat, hClear, ?_⟩
  intro packetGap outputHeight receiverPad hGap hOutput depth side outerSide firstMesh hFatM hClearM hDepthM
    κ ι _ A physical room capDepth period lo hi phase G J R normal own N rodCount gap margin length q y level spineY S
    hGapM hMargin hYupper hOld B lateralPhase fine pad rim reflected hFine hPad hRim hOuter hFatPad hCore
    H expansion total D₁ D₂ hRoom hAmbient hWall
  obtain ⟨E, corner, hAll, hNormal, hExpansion, hFaces⟩ :=
    G.exists_selectedNativeFullPhaseEnclosures S lateralPhase fine pad rim hFine hPad hRim (fun i j => (hOld i j).2)
      hAmbient hWall
  let E₂ := fun i => tailLatticeBox (E i)
  let T := nativeRoomBase room
  let L := fun i => hull firstMesh (T i) (q i) (y i)
  have hHull (i : κ) : (L i).IsNestedIn (E₂ i) ∧ (E₂ i).IsNestedIn (RodPrivateColumns.transverse A) :=
    ⟨fun j => (hAll i).2.1 j.succ, fun j => (hAll i).2.2 j.succ⟩
  have hPositivePad : (0 : ℤ) < pad := Int.natCast_pos.mpr (hFine.trans_le hPad)
  have hPositiveMargin : (0 : ℤ) < margin := Int.natCast_pos.mpr (firstMesh.pos.trans_le hMargin)
  have hQin (i : κ) (j : Fin 2) :
      (E₂ i).lower j < q i j ∧ q i j + (firstMesh : ℤ) < (E₂ i).upper j := by
    have hRange := S.native.columns i (Finset.mem_univ _) j
    have hFace := hFaces i j
    have hQ (k : Fin 2) : (L i).lower k ≤ q i k ∧ q i k + (firstMesh : ℤ) ≤ (L i).upper k := by
      fin_cases k
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    have hr := hQ j
    change (H i).lower j.succ ≤ q i j ∧ q i j + (firstMesh : ℤ) ≤ (H i).upper j.succ at hr
    dsimp only [H] at hr
    change A.lower j.succ + (margin : ℤ) ≤ q i j ∧ _ at hRange
    have hu : q i j + (firstMesh : ℤ) + margin ≤ A.upper j.succ := hRange.2.1
    change (E i).lower j.succ < q i j ∧ q i j + (firstMesh : ℤ) < (E i).upper j.succ
    constructor
    · rcases hFace.1 with hh | hh <;> omega
    · rcases hFace.2.1 with hh | hh <;> omega
  have hYin (i : κ) : (E₂ i).lower 1 ≤ y i ∧ y i + (firstMesh : ℤ) ≤ (E₂ i).upper 1 :=
    ⟨((hHull i).1 1).1.trans (min_le_right _ _),
      (le_max_right _ _).trans ((hHull i).1 1).2.2⟩
  have hTl (i : κ) (j : Fin 2) : (L i).lower j ≤ (T i).lower j ∧
      (T i).upper j ≤ (L i).upper j := by
    fin_cases j
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  have hWidth (i : κ) (j : Fin 2) : (outerSide : ℤ) ≤ (E₂ i).upper j - (E₂ i).lower j := by
    have hw := (hFaces i j).2.2.2.2.2.2.2
    change (L i).upper j - (L i).lower j + (pad : ℤ) ≤ (E₂ i).upper j - (E₂ i).lower j at hw
    have hh := ((hHull i).1 j).2.1
    have hp : (outerSide : ℤ) ≤ pad := Int.ofNat_le.mpr hOuter
    omega
  have hClock (i : κ) (j : Fin 2) : (T i).upper j - (T i).lower j + 2 * (D₁ + D₂) <
      (E₂ i).upper j - (E₂ i).lower j := by
    have ht := hTl i j
    have hw := (hFaces i j).2.2.2.2.2.2.2
    change (L i).upper j - (L i).lower j + (pad : ℤ) ≤ (E₂ i).upper j - (E₂ i).lower j at hw
    omega
  have hLower (i : κ) (j : Fin 2) : (E₂ i).lower j = (L i).lower j ∨
      (fat : ℤ) ≤ (L i).lower j - (E₂ i).lower j :=
    (hFaces i j).1.imp And.left ((Int.ofNat_le.mpr hFatPad).trans ·)
  have hUpper (i : κ) (j : Fin 2) : (E₂ i).upper j = (L i).upper j ∨
      (fat : ℤ) ≤ (E₂ i).upper j - (L i).upper j :=
    (hFaces i j).2.1.imp And.left ((Int.ofNat_le.mpr hFatPad).trans ·)
  have hCorner (i : κ) (j : Fin 2) : if corner i j then (E₂ i).lower j + (outerSide : ℤ) ≤ (L i).lower j
      else (L i).upper j + (outerSide : ℤ) ≤ (E₂ i).upper j := by
    have h := (hFaces i j).2.2.2.2.2.2.1
    have hp : (outerSide : ℤ) ≤ pad := Int.ofNat_le.mpr hOuter
    cases hc : corner i j <;> simp only [hc, Bool.false_eq_true, if_false, if_true] at h ⊢
    · change (H i).upper j.succ + (outerSide : ℤ) ≤ (E i).upper j.succ
      dsimp only [H]
      omega
    · change (E i).lower j.succ + (outerSide : ℤ) ≤ (H i).lower j.succ
      dsimp only [H]
      omega
  have hEbox (i : κ) : tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (E₂ i) = E i := by
    rw [tailPrismBox_tailLatticeBox]
    apply HalfOpenLatticeBox.ext <;> funext j
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact (hNormal i).1.symm
      · simp [HalfOpenLatticeBox.axisSlab]
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp only [HalfOpenLatticeBox.axisSlab, Function.update_self, G.source_height_cast]
        have hh := (hNormal i).2
        dsimp only [nativeRoomStart]
        omega
      · simp [HalfOpenLatticeBox.axisSlab]
  let window (i : κ) := nativeCapInsetCornerBase (E₂ i) side receiverPad (corner i)
  have make (i : κ) : ∃ X : ExteriorReceiver P M a K packetGap (E i),
      X.axis = 0 ∧ X.reflected = reflected i ∧ X.height = outputHeight ∧
      (∀ j : Fin 2, (window i).lower j ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ (window i).upper j) ∧
      FiniteRegionTiling P (((E i).finsetCells \ (physical i).finsetCells) ∪ X.output) := by
    rw [← hEbox i]
    obtain ⟨X, _, hAxis, hRef, hHeight, hFrame, hPositive, _⟩ :=
      fill packetGap outputHeight receiverPad hGap hOutput firstMesh hFatM hClearM hDepthM G S hGapM hMargin hYupper hOld
        E₂ corner hHull hQin hYin hClock hLower hUpper hWidth hCorner i (reflected i)
    exact ⟨X, hAxis, hRef, hHeight, hFrame, hPositive⟩
  choose X hX hRef hHeight hFrame hPositive using make
  refine ⟨E, window, X, (fun i => ⟨fun j => ⟨((hAll i).2.1 j).1.trans ((hAll i).1 j).1,
    ((hAll i).1 j).2.1, ((hAll i).1 j).2.2.trans ((hAll i).2.1 j).2.2⟩, (hAll i).2.2⟩),
    hNormal, hExpansion, hWidth, ?_, ?_, (fun i => ⟨hX i, hRef i, hHeight i, hPositive i⟩)⟩
  · intro i j k
    exact ⟨(hFaces i j).2.2.1, (hFaces i j).2.2.2.1, (hFaces i j).2.2.2.2.1, (hFaces i j).2.2.2.2.2.1⟩
  · refine fun i => ⟨nativeCapInsetCornerBase_nested_core _ B (E₂ i) side receiverPad (corner i)
      (hHull i).2 hCore (hWidth i), ?_, ?_, hFrame i⟩
    · exact nativeCapInsetCornerBase_nested_core (E₂ i) (E₂ i) (E₂ i) side receiverPad (corner i)
        (fun j => ⟨le_rfl, ((hAll i).2.2 j.succ).2.1, le_rfl⟩)
        (fun _ => by simpa only [sub_self] using (And.intro (Int.natCast_nonneg receiverPad) (Int.natCast_nonneg receiverPad)))
        (hWidth i)
    · intro j
      simp [window, nativeCapInsetCornerBase, square]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_realizedNativePhaseOutlets_three_p2mProof_4192c58f55a3 := @ContinuousRectangleTilings.TwoAxisCondition.exists_realizedNativePhaseOutlets_three_p2mProof_4192c58f55a3
