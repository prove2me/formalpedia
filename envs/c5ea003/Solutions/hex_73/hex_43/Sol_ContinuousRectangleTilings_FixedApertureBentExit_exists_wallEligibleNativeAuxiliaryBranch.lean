-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.exists_wallEligibleNativeAuxiliaryBranch
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:15:09.486712+00:00
-- url     : https://prove2.me/submissions/869d604a-aa8e-4463-b338-7151e08fc70a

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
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
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_de.hex_de.Def_RectangleTilingsStartingCollarTrimmedInput
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_af.hex_dc.Def_RectangleTilingsNativeInputContact
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Theorems.hex_3c.hex_94.Thm_ContinuousRectangleTilings_FixedApertureBentExit_nativePathBox_eligible

/-! The early raw F/G and literal arm cuts qualify for the fixed wall reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000

namespace ContinuousRectangleTilings



theorem EarlyWallReserve.openCornerBox_eligible (A R : HalfOpenLatticeBox 3)
    (anchor : Site 3) (side : Fin 3 → Bool) (lo hi : Site 3) (reserve : ℤ)
    (hNear : ∀ j, if side j then anchor j = A.upper j ∨ anchor j < A.upper j - reserve
      else anchor j = A.lower j ∨ A.lower j + reserve < anchor j)
    (hFar : ∀ j, if side j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNested : (openCornerBox anchor side lo hi).IsNestedIn R)
    (hLo : ∀ j, lo j = 0 ∨ reserve < lo j) (hHi : ∀ j, hi j = 0 ∨ reserve < hi j)
    (hReserve : 0 ≤ reserve) : EligibleBox A (openCornerBox anchor side lo hi) reserve := by
  intro j
  have hNear' := hNear j
  have hFar' := hFar j
  have hNest := hNested j
  have hl := hLo j
  have hu := hHi j
  unfold EligibleCut
  cases hs : side j
  · simp only [hs, Bool.false_eq_true, if_false, openCornerBox] at hNear' hFar' hNest ⊢
    constructor
    · rcases hNear' with hn | hn <;> rcases hl with he | he <;> omega
    · rcases hNear' with hn | hn <;> rcases hu with he | he <;> omega
  · simp only [hs, if_true, openCornerBox] at hNear' hFar' hNest ⊢
    constructor
    · rcases hNear' with hn | hn <;> rcases hu with he | he <;> omega
    · rcases hNear' with hn | hn <;> rcases hl with he | he <;> omega

/-- The source footprint and the two unsplit G pieces use only zero and
the actual positive early native widths in every oriented coordinate. -/
theorem openCornerTerminalBoxes_eligible (A R : HalfOpenLatticeBox 3) (a : Site 3)
    (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hF : ∀ j, reserve < (f j : ℤ)) (hL : ∀ j, f j ≤ L j)
    (hNear : ∀ j, if s j then a j = A.upper j ∨ a j < A.upper j - reserve
      else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNest : ∀ t, ((openCornerArenas a s f L).terminalBoxes t).IsNestedIn R) :
    ∀ t, EarlyWallReserve.EligibleBox A ((openCornerArenas a s f L).terminalBoxes t) reserve := by
  intro t
  have bounds (j : Fin 3) : reserve < (L j : ℤ) := (hF j).trans_le (Int.ofNat_le.mpr (hL j))
  fin_cases t
  · change EarlyWallReserve.EligibleBox A (openCornerRect a s 0 (f 0) 0 (f 1) 0 (f 2)) reserve
    apply EarlyWallReserve.openCornerBox_eligible A R a s _ _ reserve hNear hFar (hNest 0) _ _ hReserve
    · intro j; fin_cases j <;> exact Or.inl rfl
    · intro j; fin_cases j <;> exact Or.inr (hF _)
  · change EarlyWallReserve.EligibleBox A (openCornerRect a s 0 (f 0) (f 1) (L 1) 0 (f 2)) reserve
    apply EarlyWallReserve.openCornerBox_eligible A R a s _ _ reserve hNear hFar (hNest 1) _ _ hReserve
    · intro j
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (hF 1)
      · exact Or.inl rfl
    · intro j
      fin_cases j
      · exact Or.inr (hF 0)
      · exact Or.inr (bounds 1)
      · exact Or.inr (hF 2)
  · change EarlyWallReserve.EligibleBox A (openCornerRect a s 0 (f 0) 0 (L 1) (f 2) (L 2)) reserve
    apply EarlyWallReserve.openCornerBox_eligible A R a s _ _ reserve hNear hFar (hNest 2) _ _ hReserve
    · intro j
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (hF 2)
    · intro j
      fin_cases j
      · exact Or.inr (hF 0)
      · exact Or.inr (bounds 1)
      · exact Or.inr (bounds 2)



end ContinuousRectangleTilings

/-! Construct each actual native branch and return its exact wall-reserve readback. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve RectilinearNetworkSkeleton

theorem FixedApertureBentExit.exists_wallEligibleNativeAuxiliaryBranch_p2mProof_c0a222f2eb22
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (B R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (fat reserve : ℕ)
    (hAxis : axis ≠ 2) (hT : fat ≤ T) (hPad : fat ≤ pad) (hF : ∀ j, fat ≤ f j)
    (hL : ∀ j, f j + fat ≤ L j) (hSpan : fat ≤ X.native.span) (hTurn : fat ≤ turnMargin)
    (hFat : reserve < fat) (hCut : (reserve : ℤ) < cut) :
    let a := openCornerAnchor F s
    let A := openCornerArenas a s f L
    let before := nativeBeforeLanding R (s 2) plane
    let enter := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    let path := X.nativePathCore R wing plane
    let landing := nativeLandingRoom R T wing X.far (s 2) plane
    (∀ j, if s j then a j = B.upper j ∨ a j < B.upper j - (reserve : ℤ)
      else a j = B.lower j ∨ B.lower j + (reserve : ℤ) < a j) →
    (∀ j, if s j then B.lower j + (reserve : ℤ) < R.lower j else R.upper j < B.upper j - (reserve : ℤ)) →
    (∀ j ≠ (2 : Fin 3), B.lower j + (reserve : ℤ) < landing.lower j ∧ landing.upper j < B.upper j - (reserve : ℤ)) →
    (∀ t, (A.terminalBoxes t).IsNestedIn R) → path ⊆ R.finsetCells →
    (fat : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    (if s 2 then (fat : ℤ) ≤ plane - R.lower 2 else (fat : ℤ) ≤ R.upper 2 - plane) →
    (∀ x ∈ enter, if s 2 then plane ≤ x 2 else x 2 < plane) →
    Disjoint enter (nativeDeliveryCollar before T X.far (s 2)).finsetCells →
    (∃ N : NativeAuxiliaryBranch fat (if axis = 0 then A.footprint.finsetCells else A.gTerminal) path landing,
      (∀ p, EligibleBox B (N.chart.cell p) reserve) ∧ ∀ p, EligibleBox B (N.inputChart.box p) reserve) ∧
    (axis = 1 → ∀ w u : Fin 2 → ℕ, f 1 + w 0 + fat ≤ L 1 → f 2 + w 1 + fat ≤ L 2 →
      let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
      ∃ N : NativeAuxiliaryBranch fat C.remainingG path landing,
        (∀ p, EligibleBox B (N.chart.cell p) reserve) ∧ ∀ p, EligibleBox B (N.inputChart.box p) reserve) := by
  intro a A before enter path landing hNear hFar hTang hTerms hPath hDepth hLanding hSide hSafe
  let G := X.nativePathChart R wing plane fat hAxis hT hPad (hF 1) (hL 0) hSpan hTurn hDepth hLanding hSide hSafe
  have hCount : G.count = 7 := rfl
  let first : Fin G.count := ⟨0, by rw [hCount]; decide⟩
  let last : Fin G.count := ⟨6, by rw [hCount]; decide⟩
  have hFirst : G.cell first = X.native.literalArmCore := rfl
  have hLast : G.cell last = landing := rfl
  have hChoice : axis = 0 ∨ axis = 1 := by
    have h : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1 := by decide
    exact h axis hAxis
  have hWeak (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hL j)
  have hReserve := Int.natCast_nonneg reserve
  have hp := Int.ofNat_lt.mpr (hFat.trans_le hPad)
  have hfw (j : Fin 3) := Int.ofNat_lt.mpr (hFat.trans_le (hF j))
  have hPos (k : Fin 7) (j : Fin 3) : (X.nativePathBox R wing plane k).lower j < (X.nativePathBox R wing plane k).upper j := by
    have he : (fat : ℤ) ≤ (X.nativePathBox R wing plane k).upper j - (X.nativePathBox R wing plane k).lower j := G.width k j
    have hf := Int.ofNat_lt.mpr (Nat.zero_le reserve |>.trans_lt hFat)
    omega
  have hQ : (placedGridRoom T X.far).finsetCells ⊆ enter := by
    intro x hx
    simpa only [enter, StackedPhysicalExit.bentTrackCells, Finset.mem_union] using
      (show x ∈ X.native.literalArmCore.finsetCells ∨
        x ∈ ((X.native.outerLink.finsetCells ∪ (placedGridRoom T X.native.site).finsetCells) ∪
          (placedGridBend T X.native.site X.far (openCornerTurnAxis axis) (s (openCornerTurnAxis axis)) false).finsetCells) ∨
        x ∈ (placedGridRoom T X.far).finsetCells from Or.inr (Or.inr hx))
  have hPathEligible (k : Fin G.count) : EligibleBox B (G.cell k) reserve :=
    X.nativePathBox_eligible B R wing plane reserve hAxis hReserve hp hfw hWeak hCut hNear hFar hPath hPos
      (fun x hx => hSide x (hQ hx)) hTang k
  have hTerm := openCornerTerminalBoxes_eligible B R a s f L reserve hReserve hfw hWeak hNear hFar hTerms
  constructor
  · by_cases h : axis = 0
    · subst axis
      let W := X.literalFInputChart fat hT hF
      refine ⟨⟨G, first, last, ?_, hLast, hCount.le⟩, hPathEligible, ?_⟩
      · exact W
      · intro p
        exact hTerm 0
    · have h1 : axis = 1 := hChoice.resolve_left h
      subst axis
      let W := X.literalGInputChart fat hT hF hWeak (hL 1) (hL 2)
      refine ⟨⟨G, first, last, ?_, hLast, hCount.le⟩, hPathEligible, ?_⟩
      · exact W
      · intro p
        change EligibleBox B (A.gPiece p) reserve
        fin_cases p
        · exact hTerm 1
        · exact hTerm 2
  · intro h w u hY hZ C
    subst axis
    let W := X.startingTrimmedGInputChart w u fat hT hF (hWeak 0) hY hZ
    have hY' := (Nat.le_add_right _ _).trans hY
    have hZ' := (Nat.le_add_right _ _).trans hZ
    have hCL (j : Fin 3) : C.bufferedWidths j ≤ C.carrierWidth j := by
      fin_cases j
      · exact hWeak 0
      · exact hY'
      · exact hZ'
    let f' := C.bufferedWidths
    let A' := openCornerArenas a s f' L
    have hF' (j : Fin 3) : (reserve : ℤ) < (f' j : ℤ) := by
      have hLe : f j ≤ f' j := by
        fin_cases j <;> simp [f', C, StartingColumnCollar.bufferedWidths]
      exact (hfw j).trans_le (Int.ofNat_le.mpr hLe)
    have hCarrier : A.carrier.finsetCells ⊆ R.finsetCells := by
      intro x hx
      by_cases h : x ∈ A.footprint.finsetCells
      · exact (hTerms 0).finsetCells_subset h
      · have hG : x ∈ A.gTerminal := by
          rw [(openCornerArenas_partitions a s f L hWeak).gTerminal_eq]
          exact Finset.mem_sdiff.mpr ⟨hx, h⟩
        exact (Finset.union_subset (hTerms 1).finsetCells_subset (hTerms 2).finsetCells_subset : A.gTerminal ⊆ _)
          hG
    have hPart := openCornerArenas_partitions a s f' L hCL
    have hCountW : W.count = 2 := rfl
    let tag (v : Fin 2) : Fin W.count := v.cast hCountW.symm
    have hReadG (v : Fin 2) : W.box (tag v) = A'.gPiece v := by fin_cases v <;> rfl
    have hGPos (v : Fin 2) (j : Fin 3) : (A'.gPiece v).lower j < (A'.gPiece v).upper j := by
      have hh := W.fat (tag v) j
      rw [hReadG] at hh
      have h := Int.ofNat_lt.mpr (Nat.zero_le reserve |>.trans_lt hFat)
      omega
    have hGS (v : Fin 2) : (A'.gPiece v).finsetCells ⊆ A'.gTerminal := by
      fin_cases v
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hGR (v : Fin 2) : (A'.gPiece v).IsNestedIn R := by
      apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset (hGPos v)
      exact (hGS v).trans ((Finset.sdiff_subset.trans hCarrier) |> fun h => hPart.gTerminal_eq ▸ h)
    have hA' : A'.footprint.IsNestedIn R := by
      apply HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset
      · intro j
        have hh := hF' j
        have hW : A'.footprint.upper j - A'.footprint.lower j = (f' j : ℤ) := by
          fin_cases j <;> simp [A', openCornerArenas, openCornerRect_width]
        omega
      · exact hPart.footprint_inCarrier.trans hCarrier
    have hElig := openCornerTerminalBoxes_eligible B R a s f' L reserve hReserve hF' hCL hNear hFar (by
      intro t
      fin_cases t
      · exact hA'
      · exact hGR 0
      · exact hGR 1)
    have hGElig (v : Fin 2) : EligibleBox B (A'.gPiece v) reserve := by
      fin_cases v
      · exact hElig 1
      · exact hElig 2
    refine ⟨⟨G, first, last, W, hLast, hCount.le⟩, hPathEligible, ?_⟩
    intro p
    change EligibleBox B (W.box p) reserve
    let v : Fin 2 := p.cast hCountW
    have hp : tag v = p := Fin.ext rfl
    rw [← hp, hReadG]
    exact hGElig v

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.exists_wallEligibleNativeAuxiliaryBranch_p2mProof_c0a222f2eb22 := @ContinuousRectangleTilings.FixedApertureBentExit.exists_wallEligibleNativeAuxiliaryBranch_p2mProof_c0a222f2eb22
