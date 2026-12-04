-- Prove2me | solution 1 for ContinuousRectangleTilings.StackedPhysicalExit.exists_bentTrack_detourEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:18:02.984598+00:00
-- url     : https://prove2.me/submissions/78fd1fb5-6884-4eca-9be8-b2acbc13eeec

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
import Mathlib.Tactic.FinCases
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
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact rectangular envelopes for the literal staggered exit tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

/-- The rectangular track envelope keeps the original entrance plane,
adds one padding unit elsewhere, and adds precisely one unit on each
side of the known vertical band. -/
theorem StackedPhysicalExit.exists_bentTrack_detourEnvelope_p2mProof_1ba2a0023e1d
    {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hJ : (2 : Fin 3) ≠ j) (hAxis : (2 : Fin 3) ≠ axis)
    (hJA : j ≠ axis) (hAlign : ∀ k ≠ j, q k = E.site k) (hT : 0 < T) :
    let O := (E.bentTrackCells q j : Set (Site 3))
    ∃ B : HalfOpenLatticeBox 3,
      (∀ k, B.lower k < B.upper k) ∧
      (if s axis then B.upper axis else B.lower axis) =
        physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis) ∧
      B.lower 2 = (placedGridRoom T E.site).lower 2 - 1 ∧
      B.upper 2 = (placedGridRoom T E.site).upper 2 + 1 ∧
      O ⊆ B.cells ∧
      (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = true) → B.lower k < y k) ∧
      (∀ y ∈ O, ∀ k, (k ≠ axis ∨ s axis = false) → y k + 1 < B.upper k) ∧
      ∀ C : HalfOpenLatticeBox 3,
        (∀ k, C.lower k + 1 ≤ (placedGridRoom T E.site).lower k ∧
          (placedGridRoom T E.site).upper k + 1 ≤ C.upper k) →
        (∀ k, C.lower k + 1 ≤ (placedGridRoom T q).lower k ∧
          (placedGridRoom T q).upper k + 1 ≤ C.upper k) →
        C.lower axis ≤ physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis) →
        physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis) ≤ C.upper axis →
        B.cells ⊆ C.cells := by
  intro O
  let A := placedGridRoom T E.site
  let C := placedGridRoom T q
  let inPlane := physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis)
  let B : HalfOpenLatticeBox 3 := ⟨
    fun k => if k = axis then (if s axis then A.lower axis - 1 else inPlane)
      else min (A.lower k) (C.lower k) - 1,
    fun k => if k = axis then (if s axis then inPlane else A.upper axis + 1)
      else max (A.upper k) (C.upper k) + 1⟩
  have hWide (k : Fin 3) : A.lower k < A.upper k := by
    have h : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
    dsimp [A, placedGridRoom]
    omega
  have hSame (k : Fin 3) (hk : k ≠ j) : C.lower k = A.lower k ∧ C.upper k = A.upper k := by
    simp [A, C, placedGridRoom, hAlign k hk]
  have hNative (k : Fin 3) (hk : k ≠ axis) : E.outerLink.lower k = A.lower k ∧
      E.outerLink.upper k = A.upper k := by
    obtain ⟨hl, hu, _, _⟩ := E.profile.transverse k hk
    exact ⟨hl.symm, hu.symm⟩
  have hEndLow (hs : s axis = false) : inPlane ≤ A.lower axis := by
    have h := E.profile.end_face
    have hp : (0 : ℤ) ≤ E.span := Int.natCast_nonneg _
    simp [hs, A, inPlane, physicalChartCut, openCornerGridExitLink, openCornerBox] at h ⊢
    omega
  have hEndHigh (hs : s axis = true) : A.upper axis ≤ inPlane := by
    have h := E.profile.end_face
    have hp : (0 : ℤ) ≤ E.span := Int.natCast_nonneg _
    simp [hs, A, inPlane, physicalChartCut, openCornerGridExitLink, openCornerBox] at h ⊢
    omega
  have hNormal (y : Site 3) (hy : y ∈ O) :
      if s axis then A.lower axis ≤ y axis ∧ y axis < inPlane
      else inPlane ≤ y axis ∧ y axis < A.upper axis := by
    have hA (hn : A.lower axis ≤ y axis ∧ y axis < A.upper axis) :
        if s axis then A.lower axis ≤ y axis ∧ y axis < inPlane
        else inPlane ≤ y axis ∧ y axis < A.upper axis := by
      cases hs : s axis
      · exact ⟨(hEndLow hs).trans hn.1, hn.2⟩
      · exact ⟨hn.1, hn.2.trans_le (hEndHigh hs)⟩
    have hTail : C.lower axis = A.lower axis ∧ C.upper axis = A.upper axis := hSame axis hJA.symm
    simp only [O, Finset.mem_coe, bentTrackCells, Finset.mem_union] at hy
    rcases hy with ((h | h) | h) | h
    · have hw := (E.outerLink.mem_finsetCells_iff _).mp h axis
      have hp := E.profile.end_face
      have hwA := hWide axis
      cases hs : s axis <;>
        simp [StackedPhysicalExit.outerLink, A, inPlane, physicalChartCut, openCornerGridExitLink,
          openCornerBox, hs] at hw hp hwA ⊢ <;> omega
    · exact hA ((A.mem_finsetCells_iff _).mp h axis)
    · apply hA
      have hd := ((placedGridBend T E.site q j (s j) false).mem_finsetCells_iff _).mp h axis
      simpa [A, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJA.symm] using hd
    · apply hA
      have hd := (C.mem_finsetCells_iff _).mp h axis
      rwa [hTail.1, hTail.2] at hd
  have hAcross (y : Site 3) (hy : y ∈ O) (k : Fin 3) (hk : k ≠ axis) :
      min (A.lower k) (C.lower k) ≤ y k ∧ y k < max (A.upper k) (C.upper k) := by
    have hA (h : A.lower k ≤ y k ∧ y k < A.upper k) :
        min (A.lower k) (C.lower k) ≤ y k ∧ y k < max (A.upper k) (C.upper k) :=
      ⟨(min_le_left _ _).trans h.1, h.2.trans_le (le_max_left _ _)⟩
    have hC (h : C.lower k ≤ y k ∧ y k < C.upper k) :
        min (A.lower k) (C.lower k) ≤ y k ∧ y k < max (A.upper k) (C.upper k) :=
      ⟨(min_le_right _ _).trans h.1, h.2.trans_le (le_max_right _ _)⟩
    simp only [O, Finset.mem_coe, bentTrackCells, Finset.mem_union] at hy
    rcases hy with ((h | h) | h) | h
    · apply hA
      have hv := (E.outerLink.mem_finsetCells_iff _).mp h k
      rwa [(hNative k hk).1, (hNative k hk).2] at hv
    · exact hA ((A.mem_finsetCells_iff _).mp h k)
    · have hd := ((placedGridBend T E.site q j (s j) false).mem_finsetCells_iff _).mp h k
      by_cases he : k = j
      · subst k
        have hAw := (hWide j).le
        have hCw : C.lower j ≤ C.upper j := by
          have h : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
          dsimp [C, placedGridRoom]
          omega
        cases hs : s j
        · have hw : A.upper j ≤ y j ∧ y j < C.lower j := by
            simpa [A, C, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using hd
          exact ⟨(min_le_left _ _).trans (hAw.trans hw.1),
            hw.2.trans_le (hCw.trans (le_max_right _ _))⟩
        · have hw : C.upper j ≤ y j ∧ y j < A.lower j := by
            simpa [A, C, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using hd
          exact ⟨(min_le_right _ _).trans (hCw.trans hw.1),
            hw.2.trans_le (hAw.trans (le_max_left _ _))⟩
      · exact hA (by simpa [A, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using hd)
    · exact hC ((C.mem_finsetCells_iff _).mp h k)
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = axis
    · subst k
      cases hs : s axis
      · simp [B, hs]
        have he := hEndLow hs
        have ha := hWide axis
        omega
      · simp [B, hs]
        have he := hEndHigh hs
        have ha := hWide axis
        omega
    · simp only [B, if_neg hk]
      have ha := hWide k
      have hl := min_le_left (A.lower k) (C.lower k)
      have hu := le_max_left (A.upper k) (C.upper k)
      omega
  · cases hs : s axis <;> simp [B, inPlane, hs]
  · simp [B, A, hAxis, (hSame 2 hJ).1]
  · simp [B, A, hAxis, (hSame 2 hJ).2]
  · intro y hy k
    by_cases hk : k = axis
    · subst k
      have h := hNormal y hy
      cases hs : s axis <;> simp [B, hs] at h ⊢ <;> omega
    · have h := hAcross y hy k hk
      simp [B, hk]
      omega
  · intro y hy k hk
    rcases hk with hne | hs
    · have h := hAcross y hy k hne
      simp [B, hne]
      omega
    · by_cases hk : k = axis
      · subst k
        have h := hNormal y hy
        simp [B, hs] at h ⊢
        omega
      · have h := hAcross y hy k hk
        simp [B, hk]
        omega
  · intro y hy k hk
    rcases hk with hne | hs
    · have h := hAcross y hy k hne
      simp [B, hne]
      omega
    · by_cases hk : k = axis
      · subst k
        have h := hNormal y hy
        simp [B, hs] at h ⊢
        omega
      · have h := hAcross y hy k hk
        simp [B, hk]
        omega
  · intro Cparent hNear hFar hCutLo hCutHi x hx k
    have ha : Cparent.lower k + 1 ≤ A.lower k ∧ A.upper k + 1 ≤ Cparent.upper k := hNear k
    have hb : Cparent.lower k + 1 ≤ C.lower k ∧ C.upper k + 1 ≤ Cparent.upper k := hFar k
    have hh := hx k
    by_cases hk : k = axis
    · subst k
      change Cparent.lower axis ≤ inPlane at hCutLo
      change inPlane ≤ Cparent.upper axis at hCutHi
      cases hs : s axis <;> simp [B, hs] at hh <;> omega
    · simp only [B, if_neg hk] at hh
      constructor
      · have he := le_min ha.1 hb.1
        omega
      · have he : max (A.upper k) (C.upper k) ≤ Cparent.upper k - 1 := max_le (by omega) (by omega)
        omega







end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.StackedPhysicalExit.exists_bentTrack_detourEnvelope_p2mProof_1ba2a0023e1d := @ContinuousRectangleTilings.StackedPhysicalExit.exists_bentTrack_detourEnvelope_p2mProof_1ba2a0023e1d
