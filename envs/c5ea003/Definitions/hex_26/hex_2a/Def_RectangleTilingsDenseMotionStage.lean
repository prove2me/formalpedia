-- Prove2me | Definitions.hex_26.hex_2a.Def_RectangleTilingsDenseMotionStage
-- name    : RectangleTilingsDenseMotionStage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:18.348485+00:00
-- url     : https://prove2.me/theorems/262addbc-a0ed-5422-b3c2-191cb59ff8b4
-- title:
--   RectangleTilingsDenseMotionStage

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
import Definitions.hex_5c.hex_2d.Def_RectangleTilingsDenseTail
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_88.hex_2b.Def_RectangleTilingsSparseMotionStage
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6f.hex_17.Def_RectangleTilingsParticleMotion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive extraction and insertion of an extreme dense particle

The swept row is handled by the two periodic motion strips. All unused
grid cells and the other extension bands tile over the full height.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularBoxCell_nested {d C : ℕ} (B : HalfOpenLatticeBox d)
    (hC : 0 < C) (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (k : RegularBoxCellIndex B C) : (regularBoxCell B C k).IsNestedIn B := by
  intro i
  obtain ⟨hlo, hhi⟩ := regularBoxCell_boundaryGaps B hC hB k i
  have hw := (regularBoxCell_width B C hC k i).1
  have hc : (0 : ℤ) ≤ C := Int.natCast_nonneg _
  refine ⟨?_, by omega, ?_⟩
  · rcases hlo with h | h <;> omega
  · rcases hhi with h | h <;> omega

private theorem dense_sweep_inter_carrier {d C : ℕ} (B : HalfOpenLatticeBox d)
    (hC : 0 < C) (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (k : RegularBoxCellIndex B C) (axis : Fin d) (far : ℤ) (hfar : B.upper axis ≤ far) :
    let S := regularBoxCell B C k
    let sweep := S.axisSlab axis (S.lower axis) far
    B.finsetCells ∩ sweep.finsetCells = (regularRowTail B C k axis).finsetCells := by
  let S := regularBoxCell B C k
  have hnest := regularBoxCell_nested B hC hB k
  ext u
  rw [regularRowTail_axisSlab B hB k axis, Finset.mem_inter,
    HalfOpenLatticeBox.mem_axisSlab_finsetCells, HalfOpenLatticeBox.mem_axisSlab_finsetCells]
  change (u ∈ B.finsetCells ∧ S.lower axis ≤ u axis ∧ u axis < far ∧
      (∀ i ≠ axis, S.lower i ≤ u i ∧ u i < S.upper i)) ↔ _
  constructor
  · rintro ⟨hu, hlow, _, htrans⟩
    exact ⟨hlow, ((B.mem_finsetCells_iff u).mp hu axis).2, htrans⟩
  · rintro ⟨hlo, hhi, ht⟩
    refine ⟨(B.mem_finsetCells_iff u).mpr ?_, hlo, hhi.trans_le hfar, ht⟩
    intro i
    by_cases he : i = axis
    · subst i
      exact ⟨(hnest axis).1.trans hlo, hhi⟩
    · exact ⟨(hnest i).1.trans (ht i he).1, (ht i he).2.trans_le (hnest i).2.2⟩

private theorem fill_dense_extension {d C : ℕ} {P : Finset (Box d)}
    (hfill : ∀ D : HalfOpenLatticeBox d, (∀ i, (C : ℤ) ≤ D.upper i - D.lower i) →
      FiniteRegionTiling P D.finsetCells)
    (B : HalfOpenLatticeBox d) (hC : 0 < C) (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (k : RegularBoxCellIndex B C) (axis : Fin d) (far : ℤ)
    (hfar : (C : ℤ) ≤ far - B.upper axis) :
    let S := regularBoxCell B C k
    let X := B.axisSlab axis (B.upper axis) far
    let sweep := S.axisSlab axis (S.lower axis) far
    FiniteRegionTiling P (X.finsetCells \ sweep.finsetCells) := by
  let S := regularBoxCell B C k
  let X := B.axisSlab axis (B.upper axis) far
  let Y := S.axisSlab axis (B.upper axis) far
  let sweep := S.axisSlab axis (S.lower axis) far
  have hn := regularBoxCell_nested B hC hB k
  have hXY : X.finsetCells \ sweep.finsetCells = X.finsetCells \ Y.finsetCells := by
    ext u
    simp only [X, sweep, Y, Finset.mem_sdiff, HalfOpenLatticeBox.mem_axisSlab_finsetCells]
    constructor
    · rintro ⟨hx, hno⟩
      exact ⟨hx, fun hy => hno ⟨((hn axis).2.1.trans (hn axis).2.2).trans hy.1, hy.2⟩⟩
    · rintro ⟨hx, hno⟩
      exact ⟨hx, fun hs => hno ⟨hx.1, hs.2⟩⟩
  change FiniteRegionTiling P (X.finsetCells \ sweep.finsetCells)
  rw [hXY]
  apply shell_tiling_of_thick_margins hfill (A := X) (H := Y)
  · intro i
    by_cases he : i = axis
    · subst i
      have hf : B.upper axis ≤ far := by omega
      simpa [X, Y, HalfOpenLatticeBox.axisSlab] using hf
    · simpa [X, Y, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using hn i
  · intro i
    by_cases he : i = axis
    · subst i
      simpa [X, HalfOpenLatticeBox.axisSlab] using hfar
    · simpa [X, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using hB i
  · intro i
    by_cases he : i = axis
    · subst i
      simpa [Y, HalfOpenLatticeBox.axisSlab] using hfar
    · simpa [Y, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using
        (regularBoxCell_width B C hC k i).1
  · intro i
    by_cases he : i = axis
    · subst i
      simp [X, Y, HalfOpenLatticeBox.axisSlab]
    · have hmargin : S.lower i - B.lower i = 0 ∨ (C : ℤ) ≤ S.lower i - B.lower i :=
        (regularBoxCell_boundaryGaps B hC hB k i).1.imp (fun h => sub_eq_zero.mpr h) id
      simpa [X, Y, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using hmargin
  · intro i
    by_cases he : i = axis
    · subst i
      simp [X, Y, HalfOpenLatticeBox.axisSlab]
    · have hmargin : B.upper i - S.upper i = 0 ∨ (C : ℤ) ≤ B.upper i - S.upper i :=
        (regularBoxCell_boundaryGaps B hC hB k i).2.imp
          (fun h => sub_eq_zero.mpr h.symm) id
      simpa [X, Y, HalfOpenLatticeBox.axisSlab, Function.update_of_ne he] using hmargin

/-- Tile the entire extended carrier outside the literal swept rectangle
and the other occupied old-grid cells. -/
theorem finiteRegionTiling_dense_motion_background {d C : ℕ} {P : Finset (Box d)}
    (hfill : ∀ D : HalfOpenLatticeBox d, (∀ i, (C : ℤ) ≤ D.upper i - D.lower i) →
      FiniteRegionTiling P D.finsetCells)
    (B : HalfOpenLatticeBox d) (hC : 0 < C) (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (k : RegularBoxCellIndex B C) (axis : Fin d) (far : ℤ)
    (hfar : (C : ℤ) ≤ far - B.upper axis) (others : Finset (RegularBoxCellIndex B C)) :
    let S := regularBoxCell B C k
    let sweep := S.axisSlab axis (S.lower axis) far
    let outer := B.axisSlab axis (B.lower axis) far
    let obstacles := others.biUnion (fun l => (regularBoxCell B C l).finsetCells)
    FiniteRegionTiling P (outer.finsetCells \ (sweep.finsetCells ∪ obstacles)) := by
  classical
  let S := regularBoxCell B C k
  let X := B.axisSlab axis (B.upper axis) far
  let sweep := S.axisSlab axis (S.lower axis) far
  let outer := B.axisSlab axis (B.lower axis) far
  let tail := regularRowTail B C k axis
  let obstacles := others.biUnion (fun l => (regularBoxCell B C l).finsetCells)
  have ht : B.finsetCells ∩ sweep.finsetCells = tail.finsetCells :=
    dense_sweep_inter_carrier B hC hB k axis far (by omega)
  have hlo := sub_nonneg.mp ((Int.natCast_nonneg C).trans (hB axis))
  have hout : B.finsetCells ∪ X.finsetCells = outer.finsetCells := by
    simpa [X, outer] using B.axisSlab_finsetCells_split axis (B.lower axis) (B.upper axis)
      far hlo (show B.upper axis ≤ far by omega)
  have hdis : Disjoint B.finsetCells X.finsetCells := by
    simpa [X] using B.axisSlab_finsetCells_disjoint axis (B.lower axis) (B.upper axis) far
  have hO : obstacles ⊆ B.finsetCells := by
    intro u hu
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hu
    exact regularBoxCell_subset B C hC hB l hl
  have hB' := finiteRegionTiling_regularRowTail_background B hC hB hfill k axis others
  have hX' := fill_dense_extension hfill B hC hB k axis far hfar
  have he :
      (B.finsetCells \ (tail.finsetCells ∪ obstacles)) ∪ (X.finsetCells \ sweep.finsetCells) =
        outer.finsetCells \ (sweep.finsetCells ∪ obstacles) := by
    rw [← ht, ← hout]
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (⟨hb, hn⟩ | ⟨hx, hn⟩)
      · exact ⟨Or.inl hb, fun h => hn (h.imp (fun h => ⟨hb, h⟩) id)⟩
      · exact ⟨Or.inr hx, fun h => h.elim hn
          (fun ho => Finset.disjoint_left.mp hdis (hO ho) hx)⟩
    · rintro ⟨hb | hx, hn⟩
      · exact Or.inl ⟨hb, fun h => hn (h.imp And.right id)⟩
      · exact Or.inr ⟨hx, fun hs => hn (Or.inl hs)⟩
  change FiniteRegionTiling P (outer.finsetCells \ (sweep.finsetCells ∪ obstacles))
  rw [← he]
  exact hB'.union hX' (hdis.mono Finset.sdiff_subset Finset.sdiff_subset)

/-- An extreme cell of a dense grid can move outward through its row,
or make the opposite fixed-type move, leaving the other occupied columns
in place throughout the stage. -/
theorem TwoAxisCondition.exists_denseMotionStage_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ (B : HalfOpenLatticeBox 2) (grid : ℕ)
      (k : RegularBoxCellIndex B grid) (axis : Fin 2)
      (others : Finset (RegularBoxCellIndex B grid)) (D low high : ℕ) (start : ℤ),
      let S := regularBoxCell B grid k
      let moved := S.translate (Pi.single axis (D : ℤ))
      let far := S.upper axis + (D : ℤ)
      let outer := B.axisSlab axis (B.lower axis) far
      let obstacles := others.biUnion (fun l => (regularBoxCell B grid l).finsetCells)
      let stage := tailPrismCells start (low + high) outer.finsetCells
      let kept := tailPrismCells start (low + high) obstacles
      C ≤ grid → (∀ i, (grid : ℤ) ≤ B.upper i - B.lower i) →
      (grid : ℤ) ≤ far - B.upper axis → M ∣ D →
      C ≤ low → C ≤ high → M ∣ low + high → k ∉ others →
      (∀ l ∈ others, (∀ i ≠ axis, l i = k i) → (l axis).val ≤ (k axis).val) →
      FiniteRegionTiling P (stage \ (kept ∪ (tailPrismCells start low S.finsetCells ∪
        tailPrismCells (start + (low : ℤ)) high moved.finsetCells))) ∧
      FiniteRegionTiling P (stage \ (kept ∪ (tailPrismCells start low moved.finsetCells ∪
        tailPrismCells (start + (low : ℤ)) high S.finsetCells))) := by
  obtain ⟨CB, hCB, hboxes⟩ := hP.exists_tailBoxTiling_threshold_three
  obtain ⟨CM, hmotion⟩ := hP.exists_fixedTypeMotion_threshold M hM
  let C := max CB CM
  have hC : 0 < C := hCB.trans_le (le_max_left _ _)
  have hMcut : CM ≤ C := le_max_right _ _
  refine ⟨C, hC, ?_⟩
  intro B grid k axis others D low high start
  dsimp only
  intro hg hB hfar hD hlo hhi hH hk hextreme
  let S := regularBoxCell B grid k
  let moved := S.translate (Pi.single axis (D : ℤ))
  let far := S.upper axis + (D : ℤ)
  let sweep := S.axisSlab axis (S.lower axis) far
  let outer := B.axisSlab axis (B.lower axis) far
  let obstacles := others.biUnion (fun l => (regularBoxCell B grid l).finsetCells)
  have hgrid : 0 < grid := hC.trans_le hg
  have hMB : (CM : ℤ) ≤ (grid : ℤ) := Int.ofNat_le.mpr (hMcut.trans hg)
  have hBB : (CB : ℤ) ≤ (grid : ℤ) := Int.ofNat_le.mpr ((le_max_left _ _).trans hg : CB ≤ grid)
  have hfx : (grid : ℤ) ≤ far - B.upper axis := hfar
  have hn := regularBoxCell_nested B hgrid hB k
  have ht : B.finsetCells ∩ sweep.finsetCells = (regularRowTail B grid k axis).finsetCells :=
    dense_sweep_inter_carrier B hgrid hB k axis far (by omega)
  have hsub : sweep.finsetCells ⊆ outer.finsetCells := by
    intro u hu
    obtain ⟨hla, hlu, htra⟩ := (S.mem_axisSlab_finsetCells axis (S.lower axis) far u).mp hu
    apply (B.mem_axisSlab_finsetCells axis (B.lower axis) far u).mpr
    exact ⟨(hn axis).1.trans hla, hlu,
      fun i hi => ⟨(hn i).1.trans (htra i hi).1, (htra i hi).2.trans_le (hn i).2.2⟩⟩
  have hds : Disjoint sweep.finsetCells obstacles := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨l, hl, huL⟩ := Finset.mem_biUnion.mp hv
    have he : l ≠ k := fun h => hk (h ▸ hl)
    have hnot := regularRowTail_disjoint_of_extreme B hgrid k l axis he (hextreme l hl)
    have huB := regularBoxCell_subset B grid hgrid hB l huL
    rw [← ht] at hnot
    exact Finset.disjoint_left.mp hnot (Finset.mem_inter.mpr ⟨huB, hu⟩) huL
  have hbase := finiteRegionTiling_dense_motion_background
    (fun R hR => hboxes R (fun i => hBB.trans (hR i))) B hgrid hB k axis far hfx others
  have hback := FiniteRegionTiling.tailPrism Finset.Subset.rfl start (low + high)
    (fun R hR => (hM R hR 0).trans hH) hbase
  have hsize : CM ≤ D := by
    apply Int.ofNat_le.mp
    have hs : S.upper axis ≤ B.upper axis := (hn axis).2.2
    change (grid : ℤ) ≤ S.upper axis + (D : ℤ) - B.upper axis at hfx
    omega
  obtain ⟨hmove, hreverse⟩ := hmotion S axis D low high start
    (fun i => hMB.trans (regularBoxCell_width B grid hgrid k i).1)
    hsize hD (hMcut.trans hlo) (hMcut.trans hhi)
  obtain ⟨hs, hm, _, _⟩ := left_right_base_strips axis D (hn axis).2.1
  exact ⟨assemble_particle_sweep _ _ _ _ _ _ hsub hds hback hmove
      (tailPrismCells_two_reserves hs hm _ _ _),
    assemble_particle_sweep _ _ _ _ _ _ hsub hds hback hreverse
      (tailPrismCells_two_reserves hm hs _ _ _)⟩

end ContinuousRectangleTilings


