-- Prove2me | Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
-- name    : RectangleTilingsNativeCorePrefix
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:44:02.230486+00:00
-- url     : https://prove2.me/theorems/e18edfc9-c7a8-5fc7-9fb8-fe4c7d76b6fe
-- title:
--   RectangleTilingsNativeCorePrefix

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
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_8e.hex_85.Def_RectangleTilingsNativeTrackCoreCover
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Positive literal prefixes through the entire native delivery. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The physical core left open by a native outlet, for one actual F/G
arm. It contains the original aperture, horizontal track, upright column
and wide landing room, all with their literal endpoints. -/
def FixedApertureBentExit.nativePathCore
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) : Finset (Site 3) :=
  (X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)) ∪
    (nativeDeliveryColumn (nativeBeforeLanding R (s 2) plane) T X.far (s 2)).finsetCells ∪
    (nativeLandingRoom R T wing X.far (s 2) plane).finsetCells

/-- A literal certificate for the lower part of a native converter,
with two common-period widths in each disjoint physical brick. -/
def FixedApertureBentExit.nativePathCoreCover
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (M width : ℕ)
    (hAxis : axis ≠ 2) (hT : width ≤ T) (hPad : width ≤ pad) (hf : width ≤ f 1)
    (hL : f 0 + width ≤ L 0) (hSpan : width ≤ X.native.span) (hTurn : width ≤ turnMargin)
    (hMT : M ∣ T) (hMW : M ∣ wing) :
    let before := nativeBeforeLanding R (s 2) plane
    let enter := X.native.literalArmCore.finsetCells ∪ X.native.bentTrackCells X.far (openCornerTurnAxis axis)
    (width : ℤ) ≤ (nativeDeliveryEnd before T X.far (s 2)).2 - (nativeDeliveryEnd before T X.far (s 2)).1 →
    (if s 2 then (width : ℤ) ≤ plane - R.lower 2 else (width : ℤ) ≤ R.upper 2 - plane) →
    (∀ x ∈ enter, if s 2 then plane ≤ x 2 else x 2 < plane) →
    Disjoint enter (nativeDeliveryCollar before T X.far (s 2)).finsetCells →
    CohortCoreCover M width (X.nativePathCore R wing plane) := by
  intro before enter hUD hLD hIn hClear
  let U := nativeDeliveryColumn before T X.far (s 2)
  let V := nativeLandingRoom R T wing X.far (s 2) plane
  let C := (X.literalArmCoreCover M width hAxis hT hPad hf hL hMT).union
    (X.bentTrackCoreCover M width hMT hT hSpan hTurn) X.literalArmCore_disjoint_bentTrack
  have hUwidth (j : Fin 3) : (width : ℤ) ≤ U.upper j - U.lower j := by
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab] using hUD
    · exact (nativeDeliveryColumn_tangent_width before T X.far (s 2) j hj).symm ▸ (Int.ofNat_le.mpr hT)
  have hVwidth (j : Fin 3) : (width : ℤ) ≤ V.upper j - V.lower j := by
    by_cases hj : j = 2
    · subst j
      cases hs : s 2 <;> simpa [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] using hLD
    · rw [nativeLandingRoom_tangent_width _ _ _ _ _ _ j hj]
      have ht := Int.ofNat_le.mpr hT
      have hw := Int.natCast_nonneg wing
      omega
  have hUper (j : Fin 3) (hj : j ≠ 2) : (M : ℤ) ∣ U.upper j - U.lower j := by
    rw [nativeDeliveryColumn_tangent_width _ _ _ _ _ hj]
    exact Int.natCast_dvd_natCast.mpr hMT
  let uCover : CohortCoreCover M width U.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => U) (fun _ => hUwidth)
      (fun _ => ⟨2, hUper⟩) (fun t u h => (h (Subsingleton.elim t u)).elim) (by simp)
  let vCover : CohortCoreCover M width V.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => V) (fun _ => hVwidth)
      (fun _ => ⟨2, fun j hj => nativeLandingRoom_tangent_period R T wing M X.far (s 2) plane j hj hMT hMW⟩)
      (fun t u h => (h (Subsingleton.elim t u)).elim) (by simp)
  have hTang (j : Fin 3) : (placedGridRoom T X.far).lower j ≤ (placedGridCore T X.far).lower j ∧
      (placedGridCore T X.far).upper j ≤ (placedGridRoom T X.far).upper j := by
    have ht := Int.natCast_nonneg T
    simp [placedGridCore, placedGridRoom]
    omega
  have hUcollar : U.finsetCells ⊆ (nativeDeliveryCollar before T X.far (s 2)).finsetCells := by
    intro x hx
    have hx' := (U.mem_finsetCells_iff x).mp hx
    apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
    intro j
    have hh := hx' j
    by_cases hj : j = 2
    · subst j
      simpa [U, nativeDeliveryColumn, nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab] using hh
    · simp only [nativeDeliveryCollar, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      simp only [U, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] at hh
      exact ⟨(hTang j).1.trans hh.1, hh.2.trans_le (hTang j).2⟩
  have hCut (x : Site 3) (hx : x ∈ U.finsetCells) : if s 2 then plane ≤ x 2 else x 2 < plane := by
    have h := (U.mem_finsetCells_iff x).mp hx 2
    cases hs : s 2 <;>
      simp [U, before, nativeBeforeLanding, nativeDeliveryColumn, nativeDeliveryEnd,
        HalfOpenLatticeBox.axisSlab, hs] at h ⊢ <;> omega
  have hSep : Disjoint (enter ∪ U.finsetCells) V.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h := (V.mem_finsetCells_iff x).mp hy 2
    have hh := (Finset.mem_union.mp hx).elim (hIn x) (hCut x)
    cases hs : s 2 <;> simp [V, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hs] at h hh <;> omega
  exact (C.union uCover (hClear.mono_right hUcollar)).union vCover hSep



end ContinuousRectangleTilings


