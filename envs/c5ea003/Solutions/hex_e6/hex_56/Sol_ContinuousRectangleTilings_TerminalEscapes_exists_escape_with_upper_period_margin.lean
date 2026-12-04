-- Prove2me | solution 1 for ContinuousRectangleTilings.TerminalEscapes.exists_escape_with_upper_period_margin
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:56:58.340486+00:00
-- url     : https://prove2.me/submissions/2b3592ff-bb80-4949-82fe-2b6b982e962d

import Mathlib.Tactic.FinCases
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
import Definitions.hex_a2.hex_76.Def_RectangleTilingsCombPlacement
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-!
# Bounded placement of a comb away from bounded projected obstacles

The vertical columns are selected near the supplied terminal coordinates.
Their potentially long vertical extent does not enter the search radius.
The common horizontal spine is chosen by the same finite interval argument.
This module does not replace the separate local terminal escape geometry.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings.CombPlacement

open SparseDetours





theorem branch_fat (a : ℕ) (x terminalY spineY : ℤ) :
    ∀ j, (a : ℤ) ≤ (branch a x terminalY spineY).upper j -
      (branch a x terminalY spineY).lower j := by
  intro j
  fin_cases j
  · change (a : ℤ) ≤ x + a - x
    omega
  · change (a : ℤ) ≤ max terminalY spineY + a - min terminalY spineY
    have := min_le_left terminalY spineY
    have := le_max_left terminalY spineY
    omega



theorem branch_separated {a g : ℕ} (O : HalfOpenLatticeBox 2)
    (x terminalY spineY : ℤ) (h : corridorClear a g O 0 x) :
    (branch a x terminalY spineY).SeparatedBy O g := by
  refine ⟨0, ?_⟩
  simpa only [branch, Matrix.cons_val_zero] using h











end ContinuousRectangleTilings.CombPlacement

end

/-!
# Literal three-piece terminal escapes

A source room and its private column have globally clear transverse
projections against the foreign columns. A bounded search supplies one
clear horizontal bridge. The resulting three boxes share that actual
horizontal band; no unverified planar detour is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

open SparseDetours











theorem source_mem (a : ℕ) (T : HalfOpenLatticeBox 2) (y : ℤ) :
    T.finsetCells ⊆ (sourceLeg a T y).finsetCells := by
  intro u hu
  have hh := (T.mem_finsetCells_iff u).mp hu
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hh 0
  · change min (T.lower 1) y ≤ u 1 ∧ u 1 < max (T.upper 1) (y + a)
    exact ⟨(min_le_left _ _).trans (hh 1).1, (hh 1).2.trans_le (le_max_left _ _)⟩

theorem target_mem (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    (square a q).finsetCells ⊆ (piece a T q y 2).finsetCells := by
  intro u hu
  have hh := ((square a q).mem_finsetCells_iff u).mp hu
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  intro j
  fin_cases j
  · exact hh 0
  · change min (q 1) y ≤ u 1 ∧ u 1 < max (q 1) y + a
    have hm := le_max_left (q 1) y
    have hl := (hh 1).1
    have hu := (hh 1).2
    change u 1 < q 1 + (a : ℤ) at hu
    exact ⟨(min_le_left _ _).trans hl, by omega⟩

theorem common_band (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ) :
    ∀ k, (piece a T q y k).lower 1 ≤ y ∧ y + a ≤ (piece a T q y k).upper 1 := by
  intro k
  fin_cases k
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · exact ⟨le_rfl, le_rfl⟩
  · change min (q 1) y ≤ y ∧ y + a ≤ max (q 1) y + a
    have hm := le_max_right (q 1) y
    exact ⟨min_le_right _ _, by omega⟩

theorem pieces_fat (a : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j) :
    ∀ k j, (a : ℤ) ≤ (piece a T q y k).upper j - (piece a T q y k).lower j := by
  intro k j
  fin_cases k
  · fin_cases j
    · exact hT 0
    · change (a : ℤ) ≤ max (T.upper 1) (y + a) - min (T.lower 1) y
      have ht := hT 1
      have hh := le_max_left (T.upper 1) (y + a)
      have hl := min_le_left (T.lower 1) y
      omega
  · fin_cases j
    · change (a : ℤ) ≤ max (T.upper 0) (q 0 + a) - min (T.lower 0) (q 0)
      have ht := hT 0
      have hh := le_max_left (T.upper 0) (q 0 + a)
      have hl := min_le_left (T.lower 0) (q 0)
      omega
    · change (a : ℤ) ≤ y + a - y
      omega
  · exact CombPlacement.branch_fat a _ _ _ j



theorem pieces_separated {ι : Type} (I : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (a g : ℕ) (T : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hSource : ∀ i ∈ I, T.upper 0 + (g : ℤ) ≤ (O i).lower 0 ∨
      (O i).upper 0 + (g : ℤ) ≤ T.lower 0)
    (hTarget : ∀ i ∈ I, corridorClear a g (O i) 0 (q 0))
    (hBridge : ∀ i ∈ I, corridorClear a g (O i) 1 y) :
    ∀ k i, i ∈ I → (piece a T q y k).SeparatedBy (O i) g := by
  intro k i hi
  fin_cases k
  · exact ⟨0, hSource i hi⟩
  · exact ⟨1, hBridge i hi⟩
  · exact CombPlacement.branch_separated _ _ _ _ (hTarget i hi)

theorem pieces_inside (a : ℕ) (T B : HalfOpenLatticeBox 2) (q : Site 2) (y : ℤ)
    (hT : T.IsNestedIn B)
    (hQ : ∀ j, B.lower j ≤ q j ∧ q j + (a : ℤ) ≤ B.upper j)
    (hy : B.lower 1 ≤ y ∧ y + (a : ℤ) ≤ B.upper 1) :
    ∀ k j, B.lower j ≤ (piece a T q y k).lower j ∧
      (piece a T q y k).upper j ≤ B.upper j := by
  intro k j
  fin_cases k
  · fin_cases j
    · exact ⟨(hT 0).1, (hT 0).2.2⟩
    · change B.lower 1 ≤ min (T.lower 1) y ∧ max (T.upper 1) (y + a) ≤ B.upper 1
      exact ⟨le_min (hT 1).1 hy.1, max_le (hT 1).2.2 hy.2⟩
  · fin_cases j
    · change B.lower 0 ≤ min (T.lower 0) (q 0) ∧ max (T.upper 0) (q 0 + a) ≤ B.upper 0
      exact ⟨le_min (hT 0).1 (hQ 0).1, max_le (hT 0).2.2 (hQ 0).2⟩
    · exact hy
  · fin_cases j
    · exact hQ 0
    · change B.lower 1 ≤ min (q 1) y ∧ max (q 1) y + a ≤ B.upper 1
      refine ⟨le_min (hQ 1).1 hy.1, ?_⟩
      rw [← max_add_add_right]
      exact max_le (hQ 1).2 hy.2





















end ContinuousRectangleTilings.TerminalEscapes

end

/-! Spare one forbidden-column count to keep the native escape below the final partial grid cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapes

open SparseDetours

theorem exists_escape_with_upper_period_margin_p2mProof_914f99aa0fd8 {ι : Type} (I : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (P M width a g : ℕ) (hM : 0 < M) (hP : 0 < P) (hCard : I.card ≤ P - 1)
    (hWidth : ∀ i ∈ I, (O i).upper 1 - (O i).lower 1 ≤ (width : ℤ))
    (T B : HalfOpenLatticeBox 2) (q : Site 2)
    (hT : T.IsNestedIn B) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hQ : ∀ j, B.lower j ≤ q j ∧ q j + (a : ℤ) ≤ B.upper j)
    (hRoom : 2 * reach P M width a g + a ≤ B.upper 1 - B.lower 1)
    (hSource : ∀ i ∈ I, T.upper 0 + (g : ℤ) ≤ (O i).lower 0 ∨
      (O i).upper 0 + (g : ℤ) ≤ T.lower 0)
    (hTarget : ∀ i ∈ I, corridorClear a g (O i) 0 (q 0)) :
    ∃ y : ℤ, |y - T.lower 1| ≤ reach P M width a g ∧
      Int.ModEq (M : ℤ) y (T.lower 1) ∧
      (∀ k j, B.lower j ≤ (piece a T q y k).lower j ∧ (piece a T q y k).upper j ≤ B.upper j) ∧
      (∀ k j, (a : ℤ) ≤ (piece a T q y k).upper j - (piece a T q y k).lower j) ∧
      (∀ k i, i ∈ I → (piece a T q y k).SeparatedBy (O i) g) ∧
      T.finsetCells ⊆ (piece a T q y 0).finsetCells ∧
      (square a q).finsetCells ⊆ (piece a T q y 2).finsetCells ∧
      (∀ k, (piece a T q y k).lower 1 ≤ y ∧ y + a ≤ (piece a T q y k).upper 1) ∧
      y + (a : ℤ) + M ≤ B.upper 1 := by
  have hStride : (M : ℤ) ≤ stride M width a g := by
    have hh := (roundUpMultiple_spec hM (((width + a + 2 * g + 2 * M : ℕ) : ℤ))).2.1
    change ((width + a + 2 * g + 2 * M : ℕ) : ℤ) ≤ stride M width a g at hh
    push_cast at hh
    omega
  have hReach : reach P M width a g = reach (P - 1) M width a g + stride M width a g := by
    have he : (P : ℤ) = ((P - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast (by omega : P = P - 1 + 1)
    simp only [reach]
    rw [he]
    ring
  have hNonneg : 0 ≤ reach (P - 1) M width a g := reach_nonneg _ _ _ _ _ hM
  have hMpos : (0 : ℤ) < M := Int.natCast_pos.mpr hM
  let upper := B.upper 1 - (a : ℤ) - M
  let anchor := if T.lower 1 ≤ upper then T.lower 1 else T.lower 1 - M
  have hSourceAnchor : B.lower 1 ≤ T.lower 1 ∧ T.lower 1 ≤ B.upper 1 - (a : ℤ) := by
    have hn := hT 1
    have hf := hFat 1
    omega
  have hAnchor : B.lower 1 ≤ anchor ∧ anchor ≤ upper := by
    dsimp only [anchor]
    split_ifs with hh
    · exact ⟨hSourceAnchor.1, hh⟩
    · dsimp only [upper] at hh ⊢
      rw [hReach] at hRoom
      exact ⟨by omega, by omega⟩
  have hAnchorNear : |anchor - T.lower 1| ≤ (M : ℤ) := by
    dsimp only [anchor]
    split_ifs
    · rw [sub_self, abs_zero]
      exact hMpos.le
    · have he : T.lower 1 - (M : ℤ) - T.lower 1 = -(M : ℤ) := by ring
      rw [he, abs_neg, abs_of_nonneg hMpos.le]
  have hAnchorPhase : anchor ≡ T.lower 1 [ZMOD (M : ℤ)] := by
    dsimp only [anchor]
    split_ifs
    · exact Int.ModEq.refl _
    · have hp : (M : ℤ) ≡ 0 [ZMOD (M : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
      simpa only [sub_zero] using (Int.ModEq.refl (T.lower 1)).sub hp
  have hLookupRoom : 2 * reach (P - 1) M width a g ≤ upper - B.lower 1 := by
    dsimp only [upper]
    rw [hReach] at hRoom
    omega
  obtain ⟨y, hyl, hyu, hNear, hPhase, hClear⟩ := exists_corridor_near I O (P - 1) M width a g hM 1
    hCard hWidth (B.lower 1) upper anchor hAnchor hLookupRoom
  have hNearOriginal : |y - T.lower 1| ≤ reach P M width a g := by
    have hh := abs_sub_le y anchor (T.lower 1)
    rw [hReach]
    omega
  have hUpper : y + (a : ℤ) + M ≤ B.upper 1 := by dsimp only [upper] at hyu; omega
  exact ⟨y, hNearOriginal, hPhase.trans hAnchorPhase,
    pieces_inside a T B q y hT hQ ⟨hyl, by omega⟩, pieces_fat a T q y hFat,
    pieces_separated I O a g T q y hSource hTarget hClear, source_mem a T y, target_mem a T q y,
    common_band a T q y, hUpper⟩

end ContinuousRectangleTilings.TerminalEscapes

end

theorem solution : type_of% @ContinuousRectangleTilings.TerminalEscapes.exists_escape_with_upper_period_margin_p2mProof_914f99aa0fd8 := @ContinuousRectangleTilings.TerminalEscapes.exists_escape_with_upper_period_margin_p2mProof_914f99aa0fd8
