-- Prove2me | Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
-- name    : RectangleTilingsNativePathChart
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:48:56.973479+00:00
-- url     : https://prove2.me/theorems/8dc44606-2d72-5ee1-be04-6de5e1b75efe
-- title:
--   RectangleTilingsNativePathChart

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_af.hex_dc.Def_RectangleTilingsNativeInputContact
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_8e.hex_85.Def_RectangleTilingsNativeTrackCoreCover
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The bounded connected early auxiliary chart from an actual F/G terminal. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- All seven physical path boxes form one fat chart. This chart uses
only the fixed early fatness, independently of the late landing width. -/
def FixedApertureBentExit.nativePathChart
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (width : ℕ)
    (hAxis : axis ≠ 2) (hT : width ≤ T) (hPad : width ≤ pad) (hf : width ≤ f 1)
    (hL : f 0 + width ≤ L 0) (hSpan : width ≤ X.native.span) (hTurn : width ≤ turnMargin) :
    let before := nativeBeforeLanding R (s 2) plane
    let enter := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    (width : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    (if s 2 then (width : ℤ) ≤ plane - R.lower 2 else (width : ℤ) ≤ R.upper 2 - plane) →
    (∀ x ∈ enter, if s 2 then plane ≤ x 2 else x 2 < plane) →
    Disjoint enter (nativeDeliveryCollar before T X.far (s 2)).finsetCells →
    ExteriorFatChart width (X.nativePathCore R wing plane) := by
  intro before enter hUD hLD hIn hClear
  let B := X.nativePathBox R wing plane
  let U := nativeDeliveryColumn before T X.far (s 2)
  let V := nativeLandingRoom R T wing X.far (s 2) plane
  let Q := X.native.bentTrackCells X.far (openCornerTurnAxis axis)
  let track := X.native.trackBox X.far (openCornerTurnAxis axis)
  let pos (j : Fin 4) : Fin 7 := ⟨j.val + 1, by have := j.isLt; omega⟩
  have hPos (j : Fin 4) : B (pos j) = track j := by
    fin_cases j <;> rfl
  have hKind (k : Fin 7) : k = 0 ∨ (∃ j, k = pos j) ∨ k = 5 ∨ k = 6 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact Or.inr (Or.inl ⟨1, rfl⟩)
    · exact Or.inr (Or.inl ⟨2, rfl⟩)
    · exact Or.inr (Or.inl ⟨3, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hQt (j : Fin 4) : (B (pos j)).finsetCells ⊆ Q := by
    rw [hPos]
    change (track j).finsetCells ⊆ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    rw [← X.native.trackBox_cover]
    exact fun _ hx => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩
  have hUcollar : U.finsetCells ⊆ (nativeDeliveryCollar before T X.far (s 2)).finsetCells := by
    intro x hx
    apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
    intro j
    have hh := (U.mem_finsetCells_iff x).mp hx j
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hh
    · have ht := Int.natCast_nonneg T
      simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      simp only [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore] at hh
      omega
  have hUclear := hClear.mono_right hUcollar
  have hVclear : Disjoint (enter ∪ U.finsetCells) V.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h := (V.mem_finsetCells_iff x).mp hy 2
    rcases Finset.mem_union.mp hx with hx | hx
    · have hh := hIn x hx
      cases hs : s 2 <;> simp [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at h hh <;> omega
    · have hh := (U.mem_finsetCells_iff x).mp hx 2
      cases hs : s 2 <;>
        simp [U, V, before, nativeBeforeLanding, nativeDeliveryColumn, nativeDeliveryEnd,
          nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at h hh <;> omega
  have hFirst : (B 0).finsetCells ⊆ enter := Finset.subset_union_left
  have hOther (j : Fin 4) : (B (pos j)).finsetCells ⊆ enter := (hQt j).trans Finset.subset_union_right
  have hUV : Disjoint (B 5).finsetCells (B 6).finsetCells := hVclear.mono_left Finset.subset_union_right
  have hA5 : Disjoint (B 0).finsetCells (B 5).finsetCells := hUclear.mono_left hFirst
  have hA6 : Disjoint (B 0).finsetCells (B 6).finsetCells :=
    hVclear.mono_left (hFirst.trans Finset.subset_union_left)
  have hAT (j : Fin 4) : Disjoint (B 0).finsetCells (B (pos j)).finsetCells :=
    X.literalArmCore_disjoint_bentTrack.mono_right (hQt j)
  have hT5 (j : Fin 4) : Disjoint (B (pos j)).finsetCells (B 5).finsetCells := hUclear.mono_left (hOther j)
  have hT6 (j : Fin 4) : Disjoint (B (pos j)).finsetCells (B 6).finsetCells :=
    hVclear.mono_left ((hOther j).trans Finset.subset_union_left)
  have hPair : Pairwise (fun k l => Disjoint (B k).finsetCells (B l).finsetCells) := by
    intro k l hne
    rcases hKind k with rfl | ⟨u, rfl⟩ | rfl | rfl <;>
      rcases hKind l with rfl | ⟨v, rfl⟩ | rfl | rfl
    · exact (hne rfl).elim
    · exact hAT v
    · exact hA5
    · exact hA6
    · exact (hAT u).symm
    · rw [hPos, hPos]
      exact X.trackBox_pairwiseDisjoint (fun he => hne (congrArg pos he))
    · exact hT5 u
    · exact hT6 u
    · exact hA5.symm
    · exact (hT5 v).symm
    · exact (hne rfl).elim
    · exact hUV
    · exact hA6.symm
    · exact (hT6 v).symm
    · exact hUV.symm
    · exact (hne rfl).elim
  have hTrackWidth (k : Fin 4) (j : Fin 3) : (width : ℤ) ≤ (track k).upper j - (track k).lower j := by
    let C := X.bentTrackCoreCover 1 width (one_dvd _) hT hSpan hTurn
    have h := C.fat (Fintype.equivFin (Fin 4) k) j
    simpa [C, FixedApertureBentExit.bentTrackCoreCover, CohortCoreCover.ofIndexed, track] using h
  have hWidth (k : Fin 7) (j : Fin 3) : (width : ℤ) ≤ (B k).upper j - (B k).lower j := by
    rcases hKind k with rfl | ⟨u, rfl⟩ | rfl | rfl
    · let S := X.literalArmShell width hAxis hT hPad hf hL
      change (width : ℤ) ≤ X.native.literalArmCore.upper j - X.native.literalArmCore.lower j
      by_cases hj : j = axis
      · subst j
        rw [S.lower_end, S.upper_end]
        exact S.length
      · exact S.transverse j hj none
    · rw [hPos]
      exact hTrackWidth u j
    · change (width : ℤ) ≤ U.upper j - U.lower j
      by_cases hj : j = 2
      · subst j
        simpa [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab] using hUD
      · rw [nativeDeliveryColumn_tangent_width before T X.far (s 2) j hj]
        exact Int.ofNat_le.mpr hT
    · change (width : ℤ) ≤ V.upper j - V.lower j
      by_cases hj : j = 2
      · subst j
        cases hs : s 2 <;> simpa [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] using hLD
      · rw [nativeLandingRoom_tangent_width R T wing X.far (s 2) plane j hj]
        have ht := Int.ofNat_le.mpr hT
        have hw := Int.natCast_nonneg wing
        omega
  refine ⟨7, B, 0, X.nativePathBox_cover R wing plane, ?_, hWidth, X.nativePathBox_connected R wing plane width hT⟩
  intro k l h
  exact Set.disjoint_left.mpr fun x hx hy =>
    Finset.disjoint_left.mp (hPair h) (((B k).mem_finsetCells_iff x).mpr hx)
      (((B l).mem_finsetCells_iff x).mpr hy)



end ContinuousRectangleTilings


