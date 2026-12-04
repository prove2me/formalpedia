-- Prove2me | Definitions.hex_c8.hex_a6.Def_RectangleTilingsLargeHoleAnnulus
-- name    : RectangleTilingsLargeHoleAnnulus
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:52:00.421309+00:00
-- url     : https://prove2.me/theorems/c8a60dfd-4d92-5545-ae52-749769f7418b
-- title:
--   RectangleTilingsLargeHoleAnnulus

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_b8.hex_cc.Def_RectangleTilingsClippedAnnularComplex
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting

/-! Independent positive filling around one arbitrary large hole. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

/-- One sufficiently fat literal hole may touch any collection of outer
faces. Two distinct directions with a positive gap make its annular chart
connected; exact zero charge then gives a positive tiling of the shell. -/
theorem TwoAxisCondition.exists_clippedAnnularFiller_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ T : ℕ, 0 < T ∧ ∀ (outer inner : HalfOpenLatticeBox 3),
      inner.IsNestedIn outer →
      (∀ j c, let w := annularGridInterval outer inner j c
        w.1 < w.2 → (T : ℤ) ≤ w.2 - w.1) →
      (∀ j, inner.lower j < inner.upper j) →
      ∀ (ax bx : Fin 3), ax ≠ bx → ∀ (sideA sideB : Bool),
      (annularGridInterval outer inner ax (some sideA)).1 <
        (annularGridInterval outer inner ax (some sideA)).2 →
      (annularGridInterval outer inner bx (some sideB)).1 <
        (annularGridInterval outer inner bx (some sideB)).2 →
      finiteRegionCharge P (outer.finsetCells \ inner.finsetCells) = 0 →
      FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  classical
  obtain ⟨D, hD, hRoute⟩ := hP.exists_routedFatComplex_physicalHole_fill_three
  obtain ⟨M₀, hM₀, hSides⟩ := exists_pos_common_side_multiple P
  let M : ℕ+ := ⟨M₀ * (D + 1), Nat.mul_pos hM₀ (Nat.succ_pos _)⟩
  have hDM : D ≤ (M : ℕ) := by
    have hh := Nat.mul_le_mul_right (D + 1) hM₀
    simp only [Nat.one_mul] at hh
    change D ≤ M₀ * (D + 1)
    omega
  have hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ) :=
    fun R hR j => (hSides R hR j).trans (dvd_mul_right M₀ (D + 1))
  obtain ⟨minimum, a, _, _, _, hRoute⟩ := hRoute M hM hDM
  obtain ⟨K, gap, room, hFill⟩ := hRoute 27 0 0 (boxChargeCatalogueThree P M)
  let depth := a * (M : ℕ) + gap
  let pitch := a * (M : ℕ) + (M : ℕ) + gap
  let T := room + 2 * depth + 2 * gap + K * pitch + 1
  have hT : 0 < T := by dsimp only [T]; omega
  have hRoom : room ≤ T := by dsimp only [T]; omega
  have hDepth : depth ≤ T := by dsimp only [T]; omega
  have hSlot : 2 * (gap : ℤ) + ((K * pitch : ℕ) : ℤ) ≤ (T : ℤ) - 2 * (depth : ℤ) := by
    dsimp only [T]
    push_cast
    omega
  refine ⟨T, hT, ?_⟩
  intro outer inner hNest hFat hInner ax bx hne sideA sideB hA hB hZero
  obtain ⟨n, cell, adj, root, hn, hCover, hDisjoint, hWide, hSymm, hConn, _, hFrames⟩ :=
    exists_clippedAnnularComplex outer inner hNest T hFat hInner ax bx hne sideA sideB hA hB
  let old : Fin n → Finset Unit := fun _ => ∅
  let H : Fin n → Unit → HalfOpenLatticeBox 3 := fun _ _ => inner
  have hHole (v : Fin n) : (old v).biUnion (fun p => (H v p).finsetCells) = ∅ := by simp [old]
  have hResidual : Finset.univ.biUnion (fun v =>
      (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)) =
      outer.finsetCells \ inner.finsetCells := by
    simpa only [hHole, Finset.sdiff_empty] using hCover
  let frame (u v : Fin n) (_huv : u < v) (hadj : adj u v) :
      OrientedFatFaceFrame cell (a * M + gap) u v :=
    Classical.choose (hFrames depth hDepth u v hadj)
  have hFrameWidth (u v : Fin n) (huv : u < v) (hadj : adj u v) (j : Fin 3)
      (hj : j ≠ (frame u v huv hadj).frame.axis) :
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame u v huv hadj).frame.box.upper j - (frame u v huv hadj).frame.box.lower j :=
    hSlot.trans (Classical.choose_spec (hFrames depth hDepth u v hadj) j hj)
  have hCharge (v : Fin n) : finiteRegionCharge P
      ((cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)) ∈ boxChargeCatalogueThree P M := by
    rw [hHole v, Finset.sdiff_empty]
    exact hP.latticeBoxCharge_mem_catalogue_three M M.pos hM (cell v)
  have hZero' : finiteRegionCharge P (Finset.univ.biUnion (fun v =>
      (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) = 0 := by
    rw [hResidual]
    exact hZero
  have hClear (u v : Fin n) (huv : u < v) (hadj : adj u v) :
      Disjoint (frame u v huv hadj).frame.box.finsetCells
        ((old u).biUnion (fun p => (H u p).finsetCells) ∪ (old v).biUnion (fun p => (H v p).finsetCells)) := by
    simp [old]
  rw [← hResidual]
  exact hFill cell old H (by simpa only [Fintype.card_fin] using hn) hDisjoint
    (fun v j => (Int.ofNat_le.mpr hRoom).trans (hWide v j))
    (by simp [old]) (by simp [old]) (by simp [old]) (by simp [old]) (by simp [old])
    adj root hSymm hConn hCharge hZero' frame hFrameWidth hClear

/-- Endpoint form of the annular theorem: the hole is thick and each
nonzero boundary gap is thick. Two distinct axes have an actual gap. -/
theorem TwoAxisCondition.exists_largeHoleFiller_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ T : ℕ, 0 < T ∧ ∀ (outer inner : HalfOpenLatticeBox 3),
      inner.IsNestedIn outer →
      (∀ j, (T : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, inner.lower j = outer.lower j ∨ (T : ℤ) ≤ inner.lower j - outer.lower j) →
      (∀ j, inner.upper j = outer.upper j ∨ (T : ℤ) ≤ outer.upper j - inner.upper j) →
      (∃ ax bx : Fin 3, ax ≠ bx ∧
        (inner.lower ax ≠ outer.lower ax ∨ inner.upper ax ≠ outer.upper ax) ∧
        (inner.lower bx ≠ outer.lower bx ∨ inner.upper bx ≠ outer.upper bx)) →
      finiteRegionCharge P (outer.finsetCells \ inner.finsetCells) = 0 →
      FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  obtain ⟨T, hT, hFill⟩ := hP.exists_clippedAnnularFiller_three
  refine ⟨T, hT, fun outer inner hNest hInner hLower hUpper hTwo hZero => ?_⟩
  have hFat (j : Fin 3) (c : Option Bool) :
      let w := annularGridInterval outer inner j c
      w.1 < w.2 → (T : ℤ) ≤ w.2 - w.1 := by
    cases c with
    | none => exact fun _ => hInner j
    | some b =>
      cases b
      · simp only [annularGridInterval]
        intro hpos
        exact (hLower j).resolve_left (by omega)
      · simp only [annularGridInterval]
        intro hpos
        exact (hUpper j).resolve_left (by omega)
  have hInnerPos (j : Fin 3) : inner.lower j < inner.upper j := by have := hInner j; omega
  have hSide (j : Fin 3) (h : inner.lower j ≠ outer.lower j ∨ inner.upper j ≠ outer.upper j) :
      ∃ b : Bool, (annularGridInterval outer inner j (some b)).1 <
        (annularGridInterval outer inner j (some b)).2 := by
    rcases h with hl | hu
    · refine ⟨false, ?_⟩
      have hn := (hNest j).1
      change outer.lower j < inner.lower j
      omega
    · refine ⟨true, ?_⟩
      have hn := (hNest j).2.2
      change inner.upper j < outer.upper j
      omega
  obtain ⟨ax, bx, hne, hA, hB⟩ := hTwo
  obtain ⟨sideA, hsA⟩ := hSide ax hA
  obtain ⟨sideB, hsB⟩ := hSide bx hB
  exact hFill outer inner hNest hFat hInnerPos ax bx hne sideA sideB hsA hsB hZero

end ContinuousRectangleTilings


