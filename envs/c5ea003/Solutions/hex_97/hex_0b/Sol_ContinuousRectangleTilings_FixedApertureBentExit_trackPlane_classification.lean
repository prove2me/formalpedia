-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.trackPlane_classification
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:41:46.021499+00:00
-- url     : https://prove2.me/submissions/4329d9a7-ac0f-4c95-b457-1ec77f3b6642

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Native levels and mesh levels remain separated inside one exceptional chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton













private theorem pullPlane_cut (a : Site 3) (s : Fin 3 → Bool) (j : Fin 3) (x : ℤ) :
    pullPlane a s j (physicalChartCut a s j x) = x := by
  cases hs : s j <;> simp [pullPlane, physicalChartCut, hs]



private theorem room_dvd_plane (T : ℕ) (p : Site 3) (k : Fin 3) :
    (T : ℤ) ∣ (placedGridRoom T p).lower k ∧ (T : ℤ) ∣ (placedGridRoom T p).upper k := by
  have h : (T : ℤ) ∣ p k * gridPitch T := by
    refine ⟨4 * p k, ?_⟩
    simp [gridPitch]
    ring
  exact ⟨h, dvd_add h (dvd_mul_left _ _)⟩

private theorem room_levels_of_near (a : Site 3) (s : Fin 3 → Bool) (T : ℕ) (p : Site 3)
    (k : Fin 3) (z : ℤ)
    (hNear : if s k then (placedGridRoom T p).upper k = a k - z
      else (placedGridRoom T p).lower k = a k + z) :
    (pullPlane a s k ((placedGridRoom T p).lower k) = z ∨
      pullPlane a s k ((placedGridRoom T p).lower k) = z + 3 * (T : ℤ)) ∧
    (pullPlane a s k ((placedGridRoom T p).upper k) = z ∨
      pullPlane a s k ((placedGridRoom T p).upper k) = z + 3 * (T : ℤ)) := by
  have hW : (placedGridRoom T p).upper k = (placedGridRoom T p).lower k + 3 * (T : ℤ) := rfl
  cases hs : s k
  · simp [pullPlane, hs] at hNear ⊢
    exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
  · simp [pullPlane, hs] at hNear ⊢
    exact ⟨Or.inr (by omega), Or.inl (by omega)⟩

namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s axis cut)

/-- All physical endpoints of the four actual track bricks are either
the original entrance level or mesh levels in reserved intervals.
The bounds are on the initial span and the final turn, so the counts
and the absolute coordinates remain absent from the aperture test. -/
theorem trackPlane_classification_p2mProof_baa7063e0881 (lo hi : Site 3) (fat : ℕ) (hg : fat ≤ pad)
    (hSpan : fat ≤ X.native.span)
    (hSpanFit : (openCornerReach f L axis : ℤ) + X.native.span + 3 * (T : ℤ) + fat ≤ hi axis)
    (hTurnLo : let j := openCornerTurnAxis axis
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut + X.turn)
    (hTurnHi : let j := openCornerTurnAxis axis
      cut + X.turn + 3 * (T : ℤ) + fat ≤ hi j) :
    (∀ (v : Fin 4) (k : Fin 3),
      let B := X.native.trackBox X.far (openCornerTurnAxis axis) v
      let a := openCornerAnchor F s
      let valid (p : ℤ) := pullPlane a s k p ∈ nativeCuts lo hi f L k ∨
        ((T : ℤ) ∣ p) ∧ nativeMeshWindow hi f L fat k (pullPlane a s k p)
      valid (B.lower k) ∧ valid (B.upper k)) ∧
      ∀ (site : Site 3), site = X.native.site ∨ site = X.far → ∀ k,
        let a := openCornerAnchor F s
        let room := placedGridRoom T site
        nativeMeshWindow hi f L fat k (pullPlane a s k (room.lower k)) ∧
        nativeMeshWindow hi f L fat k (pullPlane a s k (room.upper k)) := by
  let a := openCornerAnchor F s
  let j := openCornerTurnAxis axis
  let E := X.native
  let R := placedGridRoom T E.site
  let W := placedGridRoom T X.far
  let main (k : Fin 3) : ℤ :=
    if k = axis then (openCornerReach f L k : ℤ) + E.span else (E.offset k : ℤ)
  let valid (k : Fin 3) (p : ℤ) := pullPlane a s k p ∈ nativeCuts lo hi f L k ∨
    ((T : ℤ) ∣ p) ∧ nativeMeshWindow hi f L fat k (pullPlane a s k p)
  have hNat : (0 : ℤ) ≤ T := Int.natCast_nonneg _
  have hNear (k : Fin 3) : if s k then R.upper k = a k - main k else R.lower k = a k + main k := by
    by_cases hk : k = axis
    · subst k
      have hp := E.profile.end_face
      cases hs : s axis
      · simp only [hs, Bool.false_eq_true, if_false] at hp
        simpa [R, a, main, openCornerGridExitLink, openCornerBox, hs] using hp.symm
      · simpa [R, a, main, openCornerGridExitLink, openCornerBox, hs] using hp
    · obtain ⟨hl, hu, _, _⟩ := E.profile.transverse k hk
      cases hs : s k
      · simpa [R, a, main, openCornerGridExitLink, openCornerBox, hs, hk] using hl
      · simpa [R, a, main, openCornerGridExitLink, openCornerBox, hs, hk] using hu
  have hWindow (k : Fin 3) (z : ℤ) (hz : z = main k ∨ z = main k + 3 * (T : ℤ)) :
      nativeMeshWindow hi f L fat k z := by
    by_cases hk : k = axis
    · subst k
      have hx : (fat : ℤ) ≤ E.span := Int.ofNat_le.mpr hSpan
      change (openCornerReach f L axis : ℤ) + (E.span : ℤ) + 3 * (T : ℤ) + (fat : ℤ) ≤ hi axis at hSpanFit
      simp only [main, if_pos rfl] at hz
      exact Or.inr (by rcases hz with rfl | rfl <;> omega)
    · obtain ⟨hmin, _, hmax⟩ := X.transverse k hk
      have ha : fat ≤ E.offset k := hg.trans ((Nat.le_add_right _ _).trans hmin)
      have hmin' : (fat : ℤ) ≤ E.offset k := Int.ofNat_le.mpr ha
      have hmax' : (E.offset k : ℤ) + 3 * (T : ℤ) + fat ≤ f k := by
        exact_mod_cast (Nat.le_trans (Nat.add_le_add_left hg (E.offset k + 3 * T)) hmax)
      simp only [main, if_neg hk] at hz
      exact Or.inl (by rcases hz with rfl | rfl <;> omega)
  have hRWindow (k : Fin 3) :
      nativeMeshWindow hi f L fat k (pullPlane a s k (R.lower k)) ∧
      nativeMeshWindow hi f L fat k (pullPlane a s k (R.upper k)) := by
    obtain ⟨hl, hu⟩ := room_levels_of_near a s T E.site k (main k) (hNear k)
    exact ⟨hWindow k _ hl, hWindow k _ hu⟩
  have hWWindow (k : Fin 3) :
      nativeMeshWindow hi f L fat k (pullPlane a s k (W.lower k)) ∧
      nativeMeshWindow hi f L fat k (pullPlane a s k (W.upper k)) := by
    by_cases hk : k = j
    · subst k
      have hl := hTurnLo
      have hu := hTurnHi
      change (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut + X.turn at hl
      change cut + X.turn + 3 * (T : ℤ) + (fat : ℤ) ≤ hi j at hu
      have he : if s j then W.upper j = a j - (cut + X.turn) else W.lower j = a j + (cut + X.turn) := by
        have h := X.turn_plane
        cases hs : s j <;> simp [W, a, hs, j] at h ⊢ <;> omega
      have hWindow' (z : ℤ) (hz : z = cut + X.turn ∨ z = cut + X.turn + 3 * (T : ℤ)) :
          nativeMeshWindow hi f L fat j z := Or.inr (by rcases hz with rfl | rfl <;> omega)
      obtain ⟨hl', hu'⟩ := room_levels_of_near a s T X.far j (cut + X.turn) he
      exact ⟨hWindow' _ hl', hWindow' _ hu'⟩
    · simpa [R, W, E, placedGridRoom, X.same k hk] using hRWindow k
  have hR (k : Fin 3) : valid k (R.lower k) ∧ valid k (R.upper k) :=
    ⟨Or.inr ⟨(room_dvd_plane T _ k).1, (hRWindow k).1⟩, Or.inr ⟨(room_dvd_plane T _ k).2, (hRWindow k).2⟩⟩
  have hW (k : Fin 3) : valid k (W.lower k) ∧ valid k (W.upper k) :=
    ⟨Or.inr ⟨(room_dvd_plane T _ k).1, (hWWindow k).1⟩, Or.inr ⟨(room_dvd_plane T _ k).2, (hWWindow k).2⟩⟩
  have hCut (k : Fin 3) : valid k (physicalChartCut a s k (openCornerReach f L k)) := by
    refine Or.inl ?_
    rw [pullPlane_cut]
    fin_cases k <;> simp [nativeCuts, openCornerReach, Nat.cast_add]
  refine ⟨?_, fun site h k => ?_⟩
  · intro v k
    fin_cases v
    · change valid k (E.outerLink.lower k) ∧ valid k (E.outerLink.upper k)
      by_cases hk : k = axis
      · subst k
        have hp := E.profile.end_face
        cases hs : s axis
        · have hl : E.outerLink.lower axis = physicalChartCut a s axis (openCornerReach f L axis) := by
            simp [StackedPhysicalExit.outerLink, a, physicalChartCut, openCornerGridExitLink, openCornerBox, hs]
          have hu : E.outerLink.upper axis = R.lower axis := by simpa [R, hs] using hp
          rw [hl, hu]
          exact ⟨hCut axis, (hR axis).1⟩
        · have hl : E.outerLink.lower axis = R.upper axis := by
            simp only [hs, if_true] at hp
            exact hp.symm
          have hu : E.outerLink.upper axis = physicalChartCut a s axis (openCornerReach f L axis) := by
            simp [StackedPhysicalExit.outerLink, a, physicalChartCut, openCornerGridExitLink, openCornerBox, hs]
          rw [hl, hu]
          exact ⟨(hR axis).2, hCut axis⟩
      · obtain ⟨hl, hu, _, _⟩ := E.profile.transverse k hk
        change R.lower k = E.outerLink.lower k at hl
        change R.upper k = E.outerLink.upper k at hu
        rw [← hl, ← hu]
        exact hR k
    · exact hR k
    · change valid k ((placedGridBend T E.site X.far j (s j) false).lower k) ∧
        valid k ((placedGridBend T E.site X.far j (s j) false).upper k)
      by_cases hk : k = j
      · subst k
        cases hs : s j
        · simpa [R, W, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using And.intro (hR j).2 (hW j).1
        · simpa [R, W, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using And.intro (hW j).2 (hR j).1
      · simpa [R, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk] using hR k
    · exact hW k
  · rcases h with rfl | rfl
    · exact hRWindow k
    · exact hWWindow k

end FixedApertureBentExit













end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.trackPlane_classification_p2mProof_baa7063e0881 := @ContinuousRectangleTilings.FixedApertureBentExit.trackPlane_classification_p2mProof_baa7063e0881
