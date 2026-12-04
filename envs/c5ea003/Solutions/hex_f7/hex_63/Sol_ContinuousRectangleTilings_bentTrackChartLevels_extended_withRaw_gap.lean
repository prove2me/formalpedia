-- Prove2me | solution 1 for ContinuousRectangleTilings.bentTrackChartLevels_extended_withRaw_gap
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:49:23.404634+00:00
-- url     : https://prove2.me/submissions/a0986771-b36b-431d-a1ee-4291b4f1f2ec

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
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Theorems.hex_97.hex_0b.Thm_ContinuousRectangleTilings_FixedApertureBentExit_trackPlane_classification

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton







theorem horizontal_eq_normal_or_turn {i : Fin 3} (hi : i ≠ 2) {j : Fin 3} (hj : j ≠ 2) :
    j = i ∨ j = openCornerTurnAxis i := by
  fin_cases i <;> fin_cases j <;> simp_all [openCornerTurnAxis]







namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)





end FixedApertureBentExit



end ContinuousRectangleTilings

end

/-! Native levels and mesh levels remain separated inside one exceptional chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton





private theorem nativeCuts_gap (lo hi : Site 3) (f L : Fin 3 → ℕ) (fat : ℕ) (j : Fin 3)
    (hl : lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : fat ≤ f j) (hL : f j + fat ≤ L j)
    (hh : (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (x y : ℤ) (hx : x ∈ nativeCuts lo hi f L j) (hy : y ∈ nativeCuts lo hi f L j)
    (hxy : x < y) : (fat : ℤ) ≤ y - x := by
  have reach : (openCornerReach f L j : ℤ) = (L j : ℤ) + if j = 1 then (f j : ℤ) else 0 := by
    fin_cases j <;> simp [openCornerReach, Nat.cast_add]
  have hF : (fat : ℤ) ≤ f j := Int.ofNat_le.mpr hf
  have hL' : (f j : ℤ) + (fat : ℤ) ≤ L j := by exact_mod_cast hL
  rw [reach] at hh
  by_cases hj : j = 1
  · subst j
    simp only [nativeCuts, if_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [if_true] at hh
    rcases hx with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
      rcases hy with (rfl | rfl | rfl | rfl | rfl) | rfl <;> omega
  · simp only [nativeCuts, hj, if_false, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [hj, if_false, add_zero] at hh
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem nativeCuts_order (lo hi : Site 3) (f L : Fin 3 → ℕ) (j : Fin 3)
    (hL : f j ≤ L j)
    (x : ℤ) (hx : x ∈ nativeCuts lo hi f L j) :
    x = lo j ∨ x = 0 ∨ x = hi j ∨ (f j : ℤ) ≤ x ∧ x ≤ openCornerReach f L j := by
  have hw : (f j : ℤ) ≤ L j := Int.ofNat_le.mpr hL
  have hv : (openCornerReach f L j : ℤ) = (L j : ℤ) + if j = 1 then (f j : ℤ) else 0 := by
    fin_cases j <;> simp [openCornerReach, Nat.cast_add]
  by_cases hj : j = 1
  · subst j
    simp only [nativeCuts, if_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [if_true] at hv
    rcases hx with (rfl | rfl | rfl | rfl | rfl) | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right; right
      rw [hv]
      omega
    · right; right; right
      rw [hv]
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · right; right; right
      rw [hv]
      omega
  · simp only [nativeCuts, hj, if_false, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [hj, if_false, add_zero] at hv
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right; right
      rw [hv]
      omega
    · right; right; right
      rw [hv]
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))





private theorem pullPlane_cut (a : Site 3) (s : Fin 3 → Bool) (j : Fin 3) (x : ℤ) :
    pullPlane a s j (physicalChartCut a s j x) = x := by
  cases hs : s j <;> simp [pullPlane, physicalChartCut, hs]

/-- Competing mesh cuts are separated by their common physical
divisibility. Native cuts are also separated from any mesh level
inside an aperture or beyond the native hull, with the stated buffers. -/
theorem nativeMeshCuts_gap (a : Site 3) (s : Fin 3 → Bool) (lo hi : Site 3) (f L : Fin 3 → ℕ)
    (T fat : ℕ) (hT : 0 < T) (hg : fat ≤ T) (j : Fin 3)
    (hl : lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : fat ≤ f j) (hL : f j + fat ≤ L j)
    (hh : (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (x y : ℤ) (hxy : x < y)
    (hx : pullPlane a s j x ∈ nativeCuts lo hi f L j ∨
      ((T : ℤ) ∣ x) ∧ nativeMeshWindow hi f L fat j (pullPlane a s j x))
    (hy : pullPlane a s j y ∈ nativeCuts lo hi f L j ∨
      ((T : ℤ) ∣ y) ∧ nativeMeshWindow hi f L fat j (pullPlane a s j y)) :
    (fat : ℤ) ≤ y - x := by
  have hR : (f j : ℤ) ≤ openCornerReach f L j := by
    have hF : f j ≤ L j := (Nat.le_add_right _ _).trans hL
    fin_cases j <;> simp [openCornerReach] at hF ⊢
    all_goals omega
  have hN : (0 : ℤ) ≤ openCornerReach f L j := Int.natCast_nonneg _
  have hOrd (n z : ℤ) (hn : n ∈ nativeCuts lo hi f L j) (hz : nativeMeshWindow hi f L fat j z) :
      n + (fat : ℤ) ≤ z ∨ z + (fat : ℤ) ≤ n := by
    rcases nativeCuts_order lo hi f L j ((Nat.le_add_right _ _).trans hL) n hn with rfl | rfl | rfl | h
    all_goals rcases hz with hz | hz <;> omega
  rcases hx with hx | ⟨hDx, hx⟩ <;> rcases hy with hy | ⟨hDy, hy⟩
  · have h := nativeCuts_gap lo hi f L fat j hl hf hL hh
    cases hs : s j
    · have hp := h (pullPlane a s j x) (pullPlane a s j y) hx hy
      simp only [pullPlane, hs, Bool.false_eq_true, if_false] at hp
      omega
    · have hp := h (pullPlane a s j y) (pullPlane a s j x) hy hx
      simp only [pullPlane, hs, if_true] at hp
      omega
  · have hp := hOrd _ _ hx hy
    cases hs : s j <;> simp [pullPlane, hs] at hp <;> omega
  · have hp := hOrd _ _ hy hx
    cases hs : s j <;> simp [pullPlane, hs] at hp <;> omega
  · obtain ⟨k, hk⟩ := dvd_sub hDy hDx
    have ht : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
    have hp : 0 < (T : ℤ) * k := by omega
    have hK : 1 ≤ k := by have := (mul_pos_iff_of_pos_left ht).mp hp; omega
    have hD : (T : ℤ) ≤ (T : ℤ) * k := by simpa using mul_le_mul_of_nonneg_left hK ht.le
    exact (Int.ofNat_le.mpr hg).trans (hk ▸ hD)

private theorem room_dvd_plane (T : ℕ) (p : Site 3) (k : Fin 3) :
    (T : ℤ) ∣ (placedGridRoom T p).lower k ∧ (T : ℤ) ∣ (placedGridRoom T p).upper k := by
  have h : (T : ℤ) ∣ p k * gridPitch T := by
    refine ⟨4 * p k, ?_⟩
    simp [gridPitch]
    ring
  exact ⟨h, dvd_add h (dvd_mul_left _ _)⟩



namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s axis cut)



end FixedApertureBentExit

/-- The inset core's two horizontal endpoint cuts lie in the same
outward mesh intervals as the full final room. -/
private theorem FixedApertureBentExit.deliveryCorePlane_classification
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hi : Site 3) (fat : ℕ) (hAxis : axis ≠ 2) (hSpan : fat ≤ X.native.span)
    (hSpanFit : (openCornerReach f L axis : ℤ) + X.native.span + 3 * (T : ℤ) + fat ≤ hi axis)
    (hTurnLo : (openCornerReach f L (openCornerTurnAxis axis) : ℤ) + (fat : ℤ) ≤ cut + X.turn)
    (hTurnHi : cut + X.turn + 3 * (T : ℤ) + (fat : ℤ) ≤ hi (openCornerTurnAxis axis))
    (j : Fin 3) (hj : j ≠ 2) :
    let a := openCornerAnchor F s
    let B := placedGridCore T X.far
    ((T : ℤ) ∣ B.lower j) ∧ ((T : ℤ) ∣ B.upper j) ∧
      nativeMeshWindow hi f L fat j (pullPlane a s j (B.lower j)) ∧
      nativeMeshWindow hi f L fat j (pullPlane a s j (B.upper j)) := by
  intro a B
  let R := placedGridRoom T X.far
  have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
  have hUpper : R.upper j = R.lower j + 3 * (T : ℤ) := rfl
  have hLow : B.lower j = R.lower j + (T : ℤ) := rfl
  have hHigh : B.upper j = R.lower j + 2 * (T : ℤ) := rfl
  have hR := (room_dvd_plane T X.far j).1
  have hD : ((T : ℤ) ∣ B.lower j) ∧ ((T : ℤ) ∣ B.upper j) := by
    rw [hLow, hHigh]
    exact ⟨dvd_add hR (dvd_refl _), dvd_add hR (dvd_mul_left _ _)⟩
  have hRanges : ∃ z : ℤ,
      ((openCornerReach f L j : ℤ) + (fat : ℤ) ≤ z ∧ z + 3 * (T : ℤ) + (fat : ℤ) ≤ hi j) ∧
      (if s j then R.upper j = a j - z else R.lower j = a j + z) := by
    rcases horizontal_eq_normal_or_turn hAxis hj with h | h
    · subst j
      refine ⟨(openCornerReach f L axis : ℤ) + X.native.span, ⟨by exact_mod_cast Nat.add_le_add_left hSpan _, hSpanFit⟩, ?_⟩
      have hSame := X.same axis (openCornerTurnAxis_ne axis).symm
      have hp := X.native.profile.end_face
      cases hs : s axis <;>
        simp [R, a, placedGridRoom, hSame, openCornerGridExitLink, openCornerBox, hs] at hp ⊢ <;> omega
    · subst j
      refine ⟨cut + X.turn, ⟨hTurnLo, hTurnHi⟩, ?_⟩
      have hp := X.turn_plane
      cases hs : s (openCornerTurnAxis axis) <;>
        simp [R, a, hs] at hp ⊢ <;> omega
  obtain ⟨z, ⟨h1, h2⟩, hPlane⟩ := hRanges
  refine ⟨hD.1, hD.2, Or.inr ?_, Or.inr ?_⟩
  all_goals cases hs : s j <;> simp [pullPlane, hs] at hPlane ⊢ <;> omega





/-- A fixed family of actual bent exits yields separated cut levels
from explicit inward and outward span budgets. -/
theorem bentTrackChartLevels_extended_withRaw_gap_p2mProof_9d5c0b941176 {I J κ : Type} [Fintype I] [Fintype J] [Fintype κ]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (extraBoxes : κ → HalfOpenLatticeBox 3)
    (lo hi : Site 3) (fat : ℕ) (hT : 0 < T) (hg : fat ≤ T) (hPad : fat ≤ pad)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let boxes := nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far)
    let levels := bentTrackChartLevels A (Sum.elim boxes extraBoxes)
    (∀ b j p, p = (extraBoxes b).lower j ∨ p = (extraBoxes b).upper j →
      p = A.lower j ∨ p = A.upper j ∨
        (∃ t, axis t ≠ 2 ∧ let R := if j = 2 then placedGridRoom T (X t).far else placedGridCore T (X t).far
          p = R.lower j ∨ p = R.upper j) ∨
        ((T : ℤ) ∣ p) ∧ ∃ z : ℤ, p = physicalChartCut a s j z ∧ nativeMeshWindow hi f L fat j z) →
    ∀ j x y, x ∈ levels j ∪ nativeRawPhysicalLevels a s f L j →
      y ∈ levels j ∪ nativeRawPhysicalLevels a s f L j → x < y → (fat : ℤ) ≤ y - x := by
  intro a A boxes levels hNew
  let valid (j : Fin 3) (p : ℤ) := pullPlane a s j p ∈ nativeCuts lo hi f L j ∨
    ((T : ℤ) ∣ p) ∧ nativeMeshWindow hi f L fat j (pullPlane a s j p)
  have hEnds (j : Fin 3) (l r : Site 3) (hl : l j ∈ nativeCuts lo hi f L j)
      (hr : r j ∈ nativeCuts lo hi f L j) :
      valid j ((openCornerBox a s l r).lower j) ∧ valid j ((openCornerBox a s l r).upper j) := by
    have h (u : ℤ) (hu : u ∈ nativeCuts lo hi f L j) :
        valid j (physicalChartCut a s j u) := Or.inl (by simpa only [pullPlane_cut] using hu)
    have h₁ := h _ hl
    have h₂ := h _ hr
    cases hs : s j
    · simpa [openCornerBox, physicalChartCut, hs] using And.intro h₁ h₂
    · simpa [openCornerBox, physicalChartCut, hs] using And.intro h₂ h₁
  have hA (j : Fin 3) : valid j (A.lower j) ∧ valid j (A.upper j) := by
    apply hEnds
    · simp [nativeCuts]
    · simp [nativeCuts]
  have hBoxes (v : Fin 3 ⊕ (I × Fin 4)) (j : Fin 3) :
      valid j ((boxes v).lower j) ∧ valid j ((boxes v).upper j) := by
    cases v with
    | inl v =>
      change valid j ((mode.obstacleBoxes a s f L v).lower j) ∧
        valid j ((mode.obstacleBoxes a s f L v).upper j)
      cases mode <;> fin_cases v <;>
        simp only [OpenCornerExteriorMode.obstacleBoxes, openCornerArenas, openCornerRect, openCornerHull,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        (apply hEnds <;> fin_cases j <;> simp [nativeCuts])
    | inr v =>
      exact ((X v.1).trackPlane_classification lo hi fat hPad (hSpan v.1) (hSpanFit v.1)
        (hTurnLo v.1) (hTurnHi v.1)).1 v.2 j
  have hExtra (b : κ) (j : Fin 3) (p : ℤ)
      (hp : p = (extraBoxes b).lower j ∨ p = (extraBoxes b).upper j) : valid j p := by
    rcases hNew b j p hp with rfl | rfl | ⟨t, hAxis, hV⟩ | ⟨hDiv, z, rfl, hWindow⟩
    · exact (hA j).1
    · exact (hA j).2
    · by_cases hj : j = 2
      · simp only [if_pos hj] at hV
        have h := ((X t).trackPlane_classification lo hi fat hPad (hSpan t) (hSpanFit t)
          (hTurnLo t) (hTurnHi t)).1 (3 : Fin 4) j
        rcases hV with rfl | rfl
        · exact h.1
        · exact h.2
      · simp only [if_neg hj] at hV
        obtain ⟨hl, hu, hL, hU⟩ := (X t).deliveryCorePlane_classification hi fat hAxis
          (hSpan t) (hSpanFit t) (hTurnLo t) (hTurnHi t) j hj
        rcases hV with rfl | rfl
        · exact Or.inr ⟨hl, hL⟩
        · exact Or.inr ⟨hu, hU⟩
    · exact Or.inr ⟨hDiv, by simpa only [pullPlane_cut] using hWindow⟩
  have hLevel (j : Fin 3) (p : ℤ) (hp : p ∈ levels j) : valid j p := by
    simp only [levels, bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | ⟨v, rfl | rfl⟩
    · exact (hA j).1
    · exact (hA j).2
    · cases v with
      | inl v => exact (hBoxes v j).1
      | inr b => exact hExtra b j _ (Or.inl rfl)
    · cases v with
      | inl v => exact (hBoxes v j).2
      | inr b => exact hExtra b j _ (Or.inr rfl)
  have hRaw (j : Fin 3) (p : ℤ) (hp : p ∈ nativeRawPhysicalLevels a s f L j) :
      valid j p := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    apply Or.inl
    rw [pullPlane_cut]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simp [nativeCuts]
    · simp [nativeCuts]
    · simp [nativeCuts]
    · fin_cases j <;> simp [nativeCuts, openCornerReach, Nat.cast_add]
  have hFull (j : Fin 3) (p : ℤ) (hp : p ∈ levels j ∪ nativeRawPhysicalLevels a s f L j) :
      valid j p := (Finset.mem_union.mp hp).elim (hLevel j p) (hRaw j p)
  intro j x y hx hy hxy
  exact nativeMeshCuts_gap a s lo hi f L T fat hT hg j (hLo j) (hf j) (hL j) (hHi j)
    x y hxy (hFull j x hx) (hFull j y hy)





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.bentTrackChartLevels_extended_withRaw_gap_p2mProof_9d5c0b941176 := @ContinuousRectangleTilings.bentTrackChartLevels_extended_withRaw_gap_p2mProof_9d5c0b941176
