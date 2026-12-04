-- Prove2me | Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
-- name    : RectangleTilingsNativePathContacts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:45:33.753503+00:00
-- url     : https://prove2.me/theorems/35efb807-e71e-5a50-9746-c2fdf758723e
-- title:
--   RectangleTilingsNativePathContacts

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
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_79.Def_RectangleTilingsNativeLandingRooms
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Actual fat contacts along the native interior prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

private theorem CorridorRoomProfile.outerFatContact
    {B C R S : HalfOpenLatticeBox 3} {axis : Fin 3} {side : Bool} {width : ℤ}
    (p : CorridorRoomProfile B C R S axis side)
    (h : ∀ j ≠ axis, width ≤ R.upper j - R.lower j) :
    FatRectangularFaceAdjacent width B R := by
  refine ⟨axis, ?_, ?_⟩
  · cases side
    · exact Or.inl p.end_face
    · exact Or.inr p.end_face
  · intro j hj
    have hs := p.transverse j hj
    rw [← hs.1, ← hs.2.1, min_self, max_self]
    exact h j hj

def FixedApertureBentExit.nativePathBox
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) : Fin 7 → HalfOpenLatticeBox 3 :=
  ![X.native.literalArmCore, X.native.outerLink, placedGridRoom T X.native.site,
    placedGridBend T X.native.site X.far (openCornerTurnAxis axis) (s (openCornerTurnAxis axis)) false,
    placedGridRoom T X.far, nativeDeliveryColumn (nativeBeforeLanding R (s 2) plane) T X.far (s 2),
    nativeLandingRoom R T wing X.far (s 2) plane]

theorem FixedApertureBentExit.nativePathBox_cover
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) :
    (Finset.univ.biUnion fun k => (X.nativePathBox R wing plane k).finsetCells) = X.nativePathCore R wing plane := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, FixedApertureBentExit.nativePathCore,
    StackedPhysicalExit.bentTrackCells, Finset.mem_union]
  constructor
  · rintro ⟨k, h⟩
    fin_cases k
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl h)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro (((h | (((h | h) | h) | h)) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩

/-- The actual seven inner primitives are connected through six full
or inherited-width faces, from the original terminal to the late landing. -/
theorem FixedApertureBentExit.nativePathBox_connected
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (R : HalfOpenLatticeBox 3) (wing : ℕ) (plane : ℤ) (width : ℕ) (hW : width ≤ T) :
    let B := X.nativePathBox R wing plane
    ∀ k, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent (width : ℤ) (B u) (B v)) 0 k := by
  intro B k
  let q := openCornerTurnAxis axis
  let E := X.native
  have hT : (width : ℤ) ≤ T := Int.ofNat_le.mpr hW
  have h3 : (width : ℤ) ≤ 3 * (T : ℤ) := by omega
  have hRoom (p : Site 3) (j : Fin 3) :
      (width : ℤ) ≤ (placedGridRoom T p).upper j - (placedGridRoom T p).lower j := by
    simpa [placedGridRoom] using h3
  have lower {U V : HalfOpenLatticeBox 3} {g : ℤ} (h : (width : ℤ) ≤ g)
      (e : FatRectangularFaceAdjacent g U V) : FatRectangularFaceAdjacent (width : ℤ) U V := by
    obtain ⟨j, hj, hT⟩ := e
    exact ⟨j, hj, fun i hi => h.trans (hT i hi)⟩
  have e01 : FatRectangularFaceAdjacent (width : ℤ) (B 0) (B 1) :=
    lower h3 X.literalArmCore_joins_link
  have e12 : FatRectangularFaceAdjacent (width : ℤ) (B 1) (B 2) :=
    E.profile.outerFatContact (fun j _ => hRoom E.site j)
  obtain ⟨pL, pR⟩ := placedGridBend_roomProfiles T E.site X.far q (s q)
    (fun j hj => (X.same j hj).symm)
  have e23 : FatRectangularFaceAdjacent (width : ℤ) (B 2) (B 3) := by
    obtain ⟨i, hi, hW⟩ := pL.outerFatContact (fun j _ => hRoom E.site j)
    refine ⟨i, hi.symm, ?_⟩
    intro j hj
    rw [min_comm, max_comm]
    exact hW j hj
  have e34 : FatRectangularFaceAdjacent (width : ℤ) (B 3) (B 4) :=
    pR.outerFatContact (fun j _ => hRoom X.far j)
  have e45 : FatRectangularFaceAdjacent (width : ℤ) (B 4) (B 5) :=
    lower hT (nativeDeliveryColumn_joins_farRoom (nativeBeforeLanding R (s 2) plane) T X.far (s 2))
  have e56 : FatRectangularFaceAdjacent (width : ℤ) (B 5) (B 6) :=
    lower hT (nativeLandingRoom_delivery_contact R T wing X.far (s 2) plane)
  let adj (u v : Fin 7) := FatRectangularFaceAdjacent (width : ℤ) (B u) (B v)
  have h1 : Relation.ReflTransGen adj 0 1 := .single e01
  have h2 : Relation.ReflTransGen adj 0 2 := h1.tail e12
  have h3' : Relation.ReflTransGen adj 0 3 := h2.tail e23
  have h4 : Relation.ReflTransGen adj 0 4 := h3'.tail e34
  have h5 : Relation.ReflTransGen adj 0 5 := h4.tail e45
  have h6 : Relation.ReflTransGen adj 0 6 := h5.tail e56
  fin_cases k
  · exact .refl
  · exact h1
  · exact h2
  · exact h3'
  · exact h4
  · exact h5
  · exact h6

end ContinuousRectangleTilings


