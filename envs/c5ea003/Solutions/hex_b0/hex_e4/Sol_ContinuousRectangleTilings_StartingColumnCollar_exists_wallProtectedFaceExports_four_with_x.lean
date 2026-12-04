-- Prove2me | solution 1 for ContinuousRectangleTilings.StartingColumnCollar.exists_wallProtectedFaceExports_four_with_x
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:07:36.697639+00:00
-- url     : https://prove2.me/submissions/3fc64992-1e82-4d73-baf5-75d3737974b1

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_3f.hex_59.Thm_ContinuousRectangleTilings_exists_primitiveBaselineExports_of_fixedRetiler_four

/-! Exact two-face collar at a physical column that persists after a starting cut. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings



namespace StartingColumnCollar

variable (C : StartingColumnCollar)

















theorem upperPiece_disjoint : Pairwise fun k l => Disjoint (C.upperPiece k).finsetCells (C.upperPiece l).finsetCells := by
  intro k l hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  fin_cases k <;> fin_cases l <;> first
    | exact hne rfl
    | simp [upperPiece, face, corner, far, mem_openCornerRect, Nat.cast_add] at hu hv
      omega











theorem extension_x_in_face (k : Fin 2) :
    (C.face k).lower 0 ≤ (C.extension k).lower 0 ∧ (C.extension k).upper 0 ≤ (C.face k).upper 0 := by
  fin_cases k <;> cases hs : C.reflected 0 <;>
    simp [face, extension, openCornerRect, openCornerBox, hs, Nat.cast_add]

theorem extension_x_meets_footprint (k : Fin 2) :
    if C.reflected 0 then (C.extension k).upper 0 = C.original.footprint.lower 0
    else (C.extension k).lower 0 = C.original.footprint.upper 0 := by
  fin_cases k <;> cases hs : C.reflected 0 <;>
    simp [extension, original, openCornerArenas, openCornerRect, openCornerBox, hs]

theorem face_other_width (k : Fin 2) (j : Fin 3) (hx : j ≠ 0) (hn : j ≠ normal k) :
    (C.face k).upper j - (C.face k).lower j = (C.footprintWidth j : ℤ) := by
  fin_cases k <;> fin_cases j <;> simp_all [face, normal, openCornerRect_width, Nat.cast_add]



/-- The literal normal endpoints of an exported face support have
the stated margins from both ambient walls, even when F touches a wall. -/
theorem face_normal_margins (B : HalfOpenLatticeBox 3) (k : Fin 2) (margin : ℤ)
    (hIn : C.original.carrier.IsNestedIn B)
    (hNear : margin ≤ (C.footprintWidth (normal k) : ℤ))
    (hFar : margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) :
    B.lower (normal k) + margin ≤ (C.face k).lower (normal k) ∧
      (C.face k).upper (normal k) + margin ≤ B.upper (normal k) := by
  have h := hIn (normal k)
  fin_cases k
  · cases hs : C.reflected 1 <;> simp [face, normal, original, openCornerArenas, openCornerRect,
      openCornerBox, hs, Nat.cast_add] at h hNear hFar ⊢ <;> omega
  · cases hs : C.reflected 2 <;> simp [face, normal, original, openCornerArenas, openCornerRect,
      openCornerBox, hs, Nat.cast_add] at h hNear hFar ⊢ <;> omega

end StartingColumnCollar
end ContinuousRectangleTilings

end

/-! Actual protected upper exports in the two free extensions of a starting column. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

private theorem exists_baseline_interval (M : ℕ+) (lo hi origin pad : ℤ)
    (hWidth : 2 * pad + (M : ℤ) ≤ hi - lo) :
    ∃ x : ℤ, lo + pad ≤ x ∧ x + pad < hi ∧ (M : ℤ) ∣ x - origin := by
  let m := roundUpMultiple (M : ℕ) (lo + pad - origin)
  obtain ⟨hd, hl, hu⟩ := roundUpMultiple_spec M.pos (lo + pad - origin)
  change (M : ℤ) ∣ m at hd
  change lo + pad - origin ≤ m at hl
  change m < lo + pad - origin + (M : ℤ) at hu
  refine ⟨origin + m, by omega, by omega, ?_⟩
  simpa only [add_sub_cancel_left] using hd

/-- The two prescribed collars export through the common upper
face, with no hypothetical normal-end inset. Only the chosen
free-x extension grows with clearance from the persistent F. -/
theorem exists_wallProtectedFaceExports_four_with_x_p2mProof_ef3fdffa6485 {P : Finset (Box 4)}
    (M : ℕ+) (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width)
    (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ radius : ℤ, 0 < radius ∧
      ∀ (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (clearance margin : ℤ)
        (movie : Fin 4) (start : ℤ) (height : ℕ),
      0 ≤ clearance → C.original.carrier.IsNestedIn B → (∀ k, (C.face k).IsNestedIn B) →
      (∀ k, margin ≤ (C.footprintWidth (normal k) : ℤ)) →
      (∀ k, margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) →
      (∀ k, 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k) →
      (∀ k, 2 * (clearance + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ)) →
      (∀ j ≠ (0 : Fin 3), 2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ)) →
      2 * width + (M : ℕ) ≤ height →
      ∃ Q : Fin 2 → HalfOpenLatticeBox 4,
        (∀ k, let support := movie.succAbove (normal k)
          (Q k).lower support = (C.face k).lower (normal k) ∧
          (Q k).upper support = (C.face k).upper (normal k) ∧
          (Q k).upper movie = start + (height : ℤ) ∧
          (∀ j ≠ support, (width : ℤ) ≤ (Q k).upper j - (Q k).lower j ∧
            (Q k).upper j - (Q k).lower j < (width : ℤ) + M) ∧
          B.lower (normal k) + margin ≤ (Q k).lower support ∧
          (Q k).upper support + margin ≤ B.upper (normal k) ∧
          (projectedLatticeBox (Q k) movie).SeparatedBy C.original.footprint clearance ∧
          (Q k).finsetCells ⊆ extrudedRegion movie start height (C.face k).finsetCells ∧
          FiniteRegionTiling P (extrudedRegion movie start height (C.face k).finsetCells \ (Q k).finsetCells) ∧
          finiteRegionCharge P (Q k).finsetCells =
            finiteRegionCharge P (extrudedRegion movie start height (C.face k).finsetCells)) ∧
        (Pairwise fun k l => (projectedLatticeBox (Q k) movie).SeparatedBy (projectedLatticeBox (Q l) movie) guard) ∧
        (∀ k, if C.reflected 0 then
          (projectedLatticeBox (Q k) movie).upper 0 + clearance ≤ C.original.footprint.lower 0
          else C.original.footprint.upper 0 + clearance ≤ (projectedLatticeBox (Q k) movie).lower 0) ∧
        (∀ k j, j ≠ normal k →
          guard ≤ (Q k).lower (movie.succAbove j) - B.lower j ∧ guard ≤ B.upper j - (Q k).upper (movie.succAbove j)) := by
  obtain ⟨radius, hRadius, chooseExports⟩ :=
    exists_primitiveBaselineExports_of_fixedRetiler_four M width hWidth retile guard hGuard
  refine ⟨radius, hRadius, ?_⟩
  intro C B clearance margin movie start height hClear hNest hFaceNest hNear hFar hPeriod hExtension hFootprint hTime
  let region (k : Fin 2) (j : Fin 3) := if j = 0 then C.extension k else C.face k
  let pad (j : Fin 3) := if j = 0 then clearance + radius + 1 else radius + 1
  have hBaseline (k : Fin 2) (j : Fin 3) : ∃ x : ℤ, j ≠ normal k →
      (region k j).lower j + pad j ≤ x ∧ x + pad j < (region k j).upper j ∧
      (M : ℤ) ∣ x - (C.face k).lower j := by
    by_cases hn : j = normal k
    · exact ⟨0, fun h => (h hn).elim⟩
    have hh : 2 * pad j + (M : ℤ) ≤ (region k j).upper j - (region k j).lower j := by
      by_cases hx : j = 0
      · subst j
        simp only [region, pad, if_true, C.extension_width_x]
        exact hExtension k
      · simp only [region, pad, if_neg hx, C.face_other_width k j hx hn]
        exact hFootprint j hx
    obtain ⟨x, hLow, hHigh, hCongr⟩ := exists_baseline_interval M ((region k j).lower j) ((region k j).upper j)
      ((C.face k).lower j) (pad j) hh
    exact ⟨x, fun _ => ⟨hLow, hHigh, hCongr⟩⟩
  choose x hX using hBaseline
  have hInside (k : Fin 2) (j : Fin 3) (hj : j ≠ normal k) :
      (C.face k).lower j + radius ≤ x k j ∧ x k j + radius < (C.face k).upper j ∧
      (M : ℤ) ∣ x k j - (C.face k).lower j := by
    obtain ⟨hl, hu, hd⟩ := hX k j hj
    by_cases hx : j = 0
    · subst j
      simp only [region, pad, if_true] at hl hu
      have hExt := C.extension_x_in_face k
      exact ⟨by omega, by omega, hd⟩
    · simp only [region, pad, if_neg hx] at hl hu
      exact ⟨by omega, by omega, hd⟩
  have hFaces : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint fun k => (C.face k).cells := by
    intro k _ l _ hne
    apply Set.disjoint_left.mpr
    intro u hu hv
    have h := C.upperPiece_disjoint (show (0 : Fin 5) ≠ 1 by decide)
    change Disjoint (C.face 0).finsetCells (C.face 1).finsetCells at h
    fin_cases k <;> fin_cases l <;> first
      | exact hne rfl
      | exact Finset.disjoint_left.mp h (((C.face 0).mem_finsetCells_iff u).mpr hu)
          (((C.face 1).mem_finsetCells_iff u).mpr hv)
      | exact Finset.disjoint_left.mp h (((C.face 0).mem_finsetCells_iff u).mpr hv)
          (((C.face 1).mem_finsetCells_iff u).mpr hu)
  obtain ⟨Q, hQ, hApart, hInset⟩ := chooseExports (Finset.univ : Finset (Fin 2)) C.face normal x movie
    (fun _ => start) (fun _ => height) hFaces (fun k _ => hInside k)
    (fun k _ => sub_pos.mp (by rw [C.face_normal_width]; exact Int.natCast_pos.mpr (hPeriod k).1))
    (fun k _ => by rw [C.face_normal_width]; exact Int.natCast_dvd_natCast.mpr (hPeriod k).2)
    (fun _ _ => hTime)

  have awayX (k : Fin 2) : if C.reflected 0 then
      (projectedLatticeBox (Q k) movie).upper 0 + clearance ≤ C.original.footprint.lower 0
      else C.original.footprint.upper 0 + clearance ≤ (projectedLatticeBox (Q k) movie).lower 0 := by
    obtain ⟨_, _, _, _, _, _, _, hBracket⟩ := hQ k (Finset.mem_univ k)
    have hX0 : (0 : Fin 3) ≠ normal k := by fin_cases k <;> decide
    obtain ⟨hLowX, hHighX, _⟩ := hX k 0 hX0
    simp only [region, pad, if_true] at hLowX hHighX
    obtain ⟨hLo, hHi⟩ := hBracket 0 hX0
    have hMeet := C.extension_x_meets_footprint k
    change if C.reflected 0 then
      (Q k).upper (movie.succAbove 0) + clearance ≤ C.original.footprint.lower 0
      else C.original.footprint.upper 0 + clearance ≤ (Q k).lower (movie.succAbove 0)
    cases h : C.reflected 0 <;>
      simp only [h, Bool.false_eq_true, if_false, if_true] at hMeet ⊢ <;> omega
  refine ⟨Q, ?_, (fun _ _ h => hApart (Finset.mem_univ _) (Finset.mem_univ _) h), awayX, ?_⟩
  · intro k
    obtain ⟨hl, hu, hTop, hFat, hSub, hTile, hCharge, _⟩ := hQ k (Finset.mem_univ k)
    have hNormal := C.face_normal_margins B k margin hNest (hNear k) (hFar k)
    have hAway : (projectedLatticeBox (Q k) movie).SeparatedBy C.original.footprint clearance := by
      refine ⟨0, ?_⟩
      have h := awayX k
      cases hs : C.reflected 0
      · exact Or.inr (by simpa only [hs, Bool.false_eq_true, if_false] using h)
      · exact Or.inl (by simpa only [hs, if_true] using h)
    exact ⟨hl, hu, hTop, hFat, hl ▸ hNormal.1, hu ▸ hNormal.2, hAway, hSub, hTile, hCharge⟩
  · intro k j hj
    have hm := hInset k (Finset.mem_univ k) j hj
    have hn := hFaceNest k j
    omega


end ContinuousRectangleTilings.StartingColumnCollar

end

theorem solution : type_of% @ContinuousRectangleTilings.StartingColumnCollar.exists_wallProtectedFaceExports_four_with_x_p2mProof_ef3fdffa6485 := @ContinuousRectangleTilings.StartingColumnCollar.exists_wallProtectedFaceExports_four_with_x_p2mProof_ef3fdffa6485
