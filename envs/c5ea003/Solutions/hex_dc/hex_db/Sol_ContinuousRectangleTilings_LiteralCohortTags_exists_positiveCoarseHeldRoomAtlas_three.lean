-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_positiveCoarseHeldRoomAtlas_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:05:00.286969+00:00
-- url     : https://prove2.me/submissions/30a39909-3c57-412d-bd13-2f4cca56b11e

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Theorems.hex_5f.hex_45.Thm_ContinuousRectangleTilings_ProjectedArray_TwoAxisCondition_exists_periodicRoom_arrayUpdates_four

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto



end ContinuousRectangleTilings

end

/-! A whole periodic holding room can be reserved in a later atlas, then positively restored around its actual arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- The density requirement inside a stored room only involves the
uniform projected filler gap. It does not grow with the later chart
mesh used to remember the entire room as one obstacle. -/
theorem TwoAxisCondition.exists_positiveStoredArrayRoom_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ maxCount : ℕ, ∃ gap room : ℕ,
        ∀ (B : HalfOpenLatticeBox 3) (A : ArrayBoundary P movie scale),
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) → A.carriers.card ≤ maxCount →
        (∀ p ∈ A.carriers, ∀ j,
          B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (A.atom p) scale).lower j ∧
          (arrayFootprint movie (A.atom p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
        ((A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
          (arrayFootprint movie (A.atom p) scale).SeparatedBy
            (arrayFootprint movie (A.atom q) scale) (gap : ℤ)) →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ A.footprintSupport) := by
  obtain ⟨D, hD, fill⟩ := ProjectedArray.TwoAxisCondition.exists_periodicRoom_arrayUpdates_four hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill M hM hDM
  refine ⟨minimum, hMin, fun scale hScale maxCount => ?_⟩
  obtain ⟨gap, room, fill⟩ := fill scale hScale maxCount
  refine ⟨gap, room, ?_⟩
  intro B A hWidth hPeriod hCount hMargin hSep
  let Z : ArrayBoundary P movie scale := { A with height := fun _ => 0 }
  have h := fill B Z (fun _ => 0) 0 M hWidth hPeriod hCount hMargin hSep (dvd_refl _)
    (fun _ _ => Nat.zero_le _) (fun _ _ => dvd_zero _)
  have hBelow : Z.below 0 = ∅ := by
    unfold ArrayBoundary.below arrayInputPrefix
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    have hh := (mem_extrudedRegion _ _ _ _ u).mp hp
    change (0 : ℤ) ≤ u movie ∧ u movie < 0 ∧ _ at hh
    omega
  have hAbove : (Z.upwardBy (fun _ => 0)).above 0 M =
      extrudedRegion movie 0 M A.footprintSupport := by
    unfold ArrayBoundary.above arrayOutputTail ArrayBoundary.footprintSupport
    rw [extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    simp [Z, ArrayBoundary.upwardBy, ArrayBoundary.atom, arrayFootprint]
  have hTile := h.positive
  rw [hBelow, hAbove] at hTile
  simp only [Finset.empty_union, ← extrudedRegion_sdiff_set] at hTile
  have hSlice := hTile.movieSlice movie 0
  have e : projectedRegionSlice movie 0 (extrudedRegion movie 0 M (B.finsetCells \ A.footprintSupport)) =
      B.finsetCells \ A.footprintSupport := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie 0 0 M _ x).trans
      (and_iff_right ⟨le_rfl, by simpa only [zero_add] using Int.natCast_pos.mpr M.pos⟩)
  rw [e] at hSlice
  exact hSlice



end ContinuousRectangleTilings

end

/-! The independent cap and other held rooms may span several coarse mesh cells. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray



theorem exists_positiveCoarseHeldRoomAtlas_three_p2mProof_cf3a43a8e145 {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ bound : ℕ, ∃ gap depth : ℕ,
      ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat actualGap widthBound : ℕ)
        (room : ι → HalfOpenLatticeBox 3) (array : ι → ArrayBoundary P movie scale)
        (long : ι → Fin 3),
      0 < mesh → fat ≤ mesh → (M : ℕ) ∣ mesh → gap ≤ actualGap → depth ≤ mesh →
      (∀ p, (array p).carriers.card ≤ bound) →
      (∀ p q, q ∈ (array p).carriers → ∀ j,
        (room p).lower j + (actualGap : ℤ) ≤ (arrayFootprint movie ((array p).atom q) scale).lower j ∧
        (arrayFootprint movie ((array p).atom q) scale).upper j + (actualGap : ℤ) ≤ (room p).upper j) →
      (∀ p, ((array p).carriers : Set (ArrayCarrier P)).Pairwise fun q r =>
        (arrayFootprint movie ((array p).atom q) scale).SeparatedBy
          (arrayFootprint movie ((array p).atom r) scale) (actualGap : ℤ)) →
      (∀ p j, (mesh : ℤ) ≤ (room p).upper j - (room p).lower j ∧ (room p).upper j - (room p).lower j ≤ (widthBound : ℤ)) →
      (∀ p j, (room p).lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ (room p).upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
      (∀ p j, B.lower j + (max fat 1 : ℕ) ≤ (room p).lower j ∧
        (room p).upper j + (max fat 1 : ℕ) ≤ B.upper j) →
      (Pairwise fun p q => (room p).SeparatedBy (room q) 1) →
      ∃ R : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (widthBound + 2)
        (fun p => (array p).footprintSupport) long, R.box = room := by
  obtain ⟨D, hD, build⟩ := hP.exists_positiveStoredArrayRoom_three movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, build⟩ := build M hM hDM
  refine ⟨minimum, hMin, fun scale hScale bound => ?_⟩
  obtain ⟨gap, depth, build⟩ := build scale hScale bound
  refine ⟨gap, depth, ?_⟩
  intro ι B phase mesh fat actualGap widthBound room array long hMesh hFat hPeriod hGap hDepth
    hCount hClear hPair hWidth hGrid hInset hApart
  have hPos (p : ι) (j : Fin 3) : (room p).lower j < (room p).upper j := by
    have hh := (hWidth p j).1
    have hm := Int.natCast_pos.mpr hMesh
    omega
  have hLo (p : ι) (j : Fin 3) : B.lower j < (room p).lower j := by
    have h := (hInset p j).1
    have h1 : (1 : ℤ) ≤ ((max fat 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  have hHi (p : ι) (j : Fin 3) : (room p).upper j < B.upper j := by
    have h := (hInset p j).2
    have h1 : (1 : ℤ) ≤ ((max fat 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
    omega
  refine ⟨{
    box := room
    contains := ?_
    nested := fun p j => ⟨(hLo p j).le, (hPos p j).le, (hHi p j).le⟩
    positive := hPos
    nonspanning := fun p => ⟨0, 1, by decide, Or.inl (hLo p 0), Or.inl (hLo p 1)⟩
    cuts := ?_
    short := ?_
    separated := hApart
    tiling := ?_ }, rfl⟩
  · intro p x hx
    obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.mp hx
    apply ((room p).mem_finsetCells_iff x).mpr
    intro j
    have hp := hClear p q hq j
    have h := ((arrayFootprint movie ((array p).atom q) scale).mem_finsetCells_iff x).mp hx j
    have hNat := Int.natCast_nonneg actualGap
    exact ⟨by omega, by omega⟩
  · intro p j
    have hf : (fat : ℤ) ≤ ((max fat 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
    have hi := hInset p j
    exact ⟨Or.inr (Or.inr ⟨(hGrid p j).1, by omega, by have h := hPos p j; omega⟩),
      Or.inr (Or.inr ⟨(hGrid p j).2, by have h := hPos p j; omega, by omega⟩)⟩
  · intro p j _
    have he := (hWidth p j).2
    change (room p).upper j + 1 - ((room p).lower j - 1) ≤ ((widthBound + 2 : ℕ) : ℤ)
    push_cast
    omega
  · intro p
    apply build (room p) (array p)
    · exact fun j => (Int.ofNat_le.mpr hDepth).trans (hWidth p j).1
    · intro j
      exact (Int.natCast_dvd_natCast.mpr hPeriod).trans
        (Int.modEq_iff_dvd.mp ((hGrid p j).1.trans (hGrid p j).2.symm))
    · exact hCount p
    · intro q hq j
      have h := hClear p q hq j
      have hG := Int.ofNat_le.mpr hGap
      exact ⟨by omega, by omega⟩
    · exact fun _ hq _ hr hne => (hPair p hq hr hne).lower_gap (Int.ofNat_le.mpr hGap)

end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_positiveCoarseHeldRoomAtlas_three_p2mProof_cf3a43a8e145 := @ContinuousRectangleTilings.LiteralCohortTags.exists_positiveCoarseHeldRoomAtlas_three_p2mProof_cf3a43a8e145
