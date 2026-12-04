-- Prove2me | solution 1 for ContinuousRectangleTilings.StationaryColumnCollar.exists_stationaryCollar_faceBaselines
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:58:31.089488+00:00
-- url     : https://prove2.me/submissions/fb979e22-b6c9-45dc-a2fe-bbf383e80255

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Locate each stationary collar outlet in the actual free extension. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

/-- Choose the baselines before the joint cap-family colouring. Any
outlet in the selected baseline neighborhood stays the prescribed
distance from the physical column. -/
theorem exists_stationaryCollar_faceBaselines_p2mProof_cc4fd316fd99 (M : ℕ+) (outer inner : HalfOpenLatticeBox 3)
    (selected : Fin 3 → Bool) (f : Fin 3 × Bool) (radius space W : ℤ)
    (hR : 0 ≤ radius) (hSpace : 0 ≤ space)
    (hInner : ∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j)
    (hGap : ∀ j b, let a := annularGridInterval outer inner j (some b)
      a.2 - a.1 = 0 ∨ a.2 - a.1 = W)
    (hFaces : ∀ j, (j, selected j) ∈ availableFaces outer inner)
    (hFace : f ∈ availableFaces outer inner)
    (hWide : space + 2 * radius + (M : ℤ) < W) (hPer : (M : ℤ) ∣ W) :
    let B := facePatch outer inner selected f
    B.lower f.1 < B.upper f.1 ∧ (M : ℤ) ∣ B.upper f.1 - B.lower f.1 ∧
    ∃ base : Site 3,
      (∀ j ≠ f.1, B.lower j + radius ≤ base j ∧ base j + radius < B.upper j ∧
        (M : ℤ) ∣ base j - B.lower j) ∧
      ∀ (Q : HalfOpenLatticeBox 3),
        (∀ j ≠ f.1, base j ≤ Q.lower j ∧ Q.upper j ≤ base j + radius) →
        Q.SeparatedBy inner space := by
  intro B
  let edge := nextAxis f.1
  have hEdge : edge ≠ f.1 := nextAxis_ne f.1
  have hCollar (g : Fin 3 × Bool) (hg : g ∈ availableFaces outer inner) :
      (annularGridInterval outer inner g.1 (some g.2)).2 -
        (annularGridInterval outer inner g.1 (some g.2)).1 = W := by
    have hPos := (Finset.mem_filter.mp hg).2
    exact (hGap g.1 g.2).resolve_left (by omega)
  obtain ⟨hLo, hHi⟩ := facePatch_support outer inner selected f
  have hNormal : B.upper f.1 - B.lower f.1 = W := by
    change (facePatch outer inner selected f).upper f.1 -
      (facePatch outer inner selected f).lower f.1 = W
    rw [hLo, hHi]
    exact hCollar f hFace
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  have hEdgeLo : B.lower edge = if selected edge then inner.lower edge else outer.lower edge := by
    simp [B, edge, facePatch, HalfOpenLatticeBox.axisSlab]
  have hEdgeHi : B.upper edge = if selected edge then outer.upper edge else inner.upper edge := by
    simp [B, edge, facePatch, HalfOpenLatticeBox.axisSlab]
  have hOther (j : Fin 3) (hj : j ≠ f.1) (he : j ≠ edge) :
      B.lower j = inner.lower j ∧ B.upper j = inner.upper j := by
    simp [B, facePatch, HalfOpenLatticeBox.axisSlab, annularGridCell, faceCode,
      annularGridInterval, Function.update_of_ne hj, Function.update_of_ne he, edge] at *
  let span := inner.upper edge - inner.lower edge
  let near := roundUpMultiple (M : ℕ) radius
  let far := roundUpMultiple (M : ℕ) (span + space + radius)
  have hNear : (M : ℤ) ∣ near ∧ radius ≤ near ∧ near < radius + (M : ℤ) :=
    roundUpMultiple_spec M.pos radius
  have hFar : (M : ℤ) ∣ far ∧ span + space + radius ≤ far ∧ far < span + space + radius + (M : ℤ) :=
    roundUpMultiple_spec M.pos (span + space + radius)
  let offset (j : Fin 3) := if j = edge ∧ selected edge then far else near
  let base (j : Fin 3) := B.lower j + offset j
  have hSpan : 0 ≤ span := by
    have h := hInner edge
    unfold span
    omega
  have hEdgeWidth := hCollar (edge, selected edge) (hFaces edge)
  refine ⟨by omega, hNormal.symm ▸ hPer, base, ?_, ?_⟩
  · intro j hj
    change B.lower j + radius ≤ B.lower j + offset j ∧
      B.lower j + offset j + radius < B.upper j ∧ (M : ℤ) ∣ B.lower j + offset j - B.lower j
    rw [add_sub_cancel_left]
    by_cases he : j = edge
    · subst j
      cases h : selected edge
      · have hW : inner.lower edge - outer.lower edge = W := by
          simpa only [h, annularGridInterval] using hEdgeWidth
        simp only [offset, eq_self, true_and, h, Bool.false_eq_true, if_false]
        simp only [h, Bool.false_eq_true, if_false] at hEdgeLo hEdgeHi
        have h := hInner edge
        exact ⟨by omega, by omega, hNear.1⟩
      · have hW : outer.upper edge - inner.upper edge = W := by
          simpa only [h, annularGridInterval] using hEdgeWidth
        simp only [offset, eq_self, true_and, h, if_true]
        simp only [h, if_true] at hEdgeLo hEdgeHi
        have hSpan' : span = inner.upper edge - inner.lower edge := rfl
        exact ⟨by omega, by omega, hFar.1⟩
    · simp only [offset, he, false_and, if_false]
      obtain ⟨hl, hu⟩ := hOther j hj he
      have h := hInner j
      exact ⟨by omega, by omega, hNear.1⟩
  · intro Q hQ
    have h := hQ edge hEdge
    change B.lower edge + offset edge ≤ Q.lower edge ∧
      Q.upper edge ≤ B.lower edge + offset edge + radius at h
    use edge
    cases hSelected : selected edge
    · left
      have hW : inner.lower edge - outer.lower edge = W := by
        simpa only [hSelected, annularGridInterval] using hEdgeWidth
      simp only [offset, eq_self, true_and, hSelected, Bool.false_eq_true, if_false] at h
      simp only [hSelected, Bool.false_eq_true, if_false] at hEdgeLo
      omega
    · right
      simp only [offset, eq_self, true_and, hSelected, if_true] at h
      simp only [hSelected, if_true] at hEdgeLo
      have hSpan' : span = inner.upper edge - inner.lower edge := rfl
      omega

end ContinuousRectangleTilings.StationaryColumnCollar

end

theorem solution : type_of% @ContinuousRectangleTilings.StationaryColumnCollar.exists_stationaryCollar_faceBaselines_p2mProof_cc4fd316fd99 := @ContinuousRectangleTilings.StationaryColumnCollar.exists_stationaryCollar_faceBaselines_p2mProof_cc4fd316fd99
