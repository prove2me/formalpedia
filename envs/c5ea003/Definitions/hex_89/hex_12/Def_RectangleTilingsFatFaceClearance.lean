-- Prove2me | Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
-- name    : RectangleTilingsFatFaceClearance
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:24:46.53159+00:00
-- url     : https://prove2.me/theorems/891231c8-05ad-50c4-84a8-a0eb4acfcc13
-- title:
--   RectangleTilingsFatFaceClearance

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Positive clearances between literal face windows and their carrier boxes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint {d : ℕ}
    {A B : HalfOpenLatticeBox d} (hA : ∀ i, A.lower i < A.upper i)
    (hB : ∀ i, B.lower i < B.upper i) (hD : Disjoint A.cells B.cells) :
    A.SeparatedBy B 0 := by
  by_contra h
  let u (i : Fin d) := max (A.lower i) (B.lower i)
  have hc (i : Fin d) : A.lower i < B.upper i ∧ B.lower i < A.upper i := by
    constructor
    · by_contra! hle
      exact h ⟨i, Or.inr (by simpa using hle)⟩
    · by_contra! hle
      exact h ⟨i, Or.inl (by simpa using hle)⟩
  have ha : u ∈ A.cells := fun i => ⟨le_max_left _ _, max_lt (hA i) (hc i).2⟩
  have hb : u ∈ B.cells := fun i => ⟨le_max_right _ _, max_lt (hc i).1 (hB i)⟩
  exact Set.disjoint_left.mp hD ha hb

theorem HalfOpenLatticeBox.endpoint_bounds_of_finset_subset {d : ℕ}
    {A B : HalfOpenLatticeBox d} (hA : ∀ j, A.lower j < A.upper j)
    (h : A.finsetCells ⊆ B.finsetCells) :
    ∀ j, B.lower j ≤ A.lower j ∧ A.upper j ≤ B.upper j := by
  intro j
  have hlo : A.lower ∈ A.finsetCells := (A.mem_finsetCells_iff _).mpr fun k => ⟨le_rfl, hA k⟩
  let u (k : Fin d) := A.upper k - 1
  have hu : u ∈ A.finsetCells := by
    apply (A.mem_finsetCells_iff _).mpr
    intro k
    have hw := hA k
    change A.lower k ≤ A.upper k - 1 ∧ A.upper k - 1 < A.upper k
    omega
  have hhi := ((B.mem_finsetCells_iff u).mp (h hu) j).2
  change A.upper j - 1 < B.upper j at hhi
  exact ⟨((B.mem_finsetCells_iff _).mp (h hlo) j).1, by omega⟩

namespace FatFaceFrame

variable {V : Type*} {cell : V → HalfOpenLatticeBox 3} {D : ℕ}

/-- Retain the same actual face and trim the tangential coordinates.
The smaller normal strip leaves the requested margin inside the outer one. -/
def trim (F : FatFaceFrame cell D) (d gap : ℕ) (hgap : d + gap ≤ D) : FatFaceFrame cell d where
  lowerCell := F.lowerCell
  upperCell := F.upperCell
  axis := F.axis
  level := F.level
  box :=
    ⟨fun k => if k = F.axis then F.level - (d : ℤ) else F.box.lower k + (gap : ℤ),
      fun k => if k = F.axis then F.level + (d : ℤ) else F.box.upper k - (gap : ℤ)⟩
  lowerFace := F.lowerFace
  upperFace := F.upperFace
  boxLower := if_pos rfl
  boxUpper := if_pos rfl
  lowerDepth := by
    simp
    have h := F.lowerDepth
    rw [F.boxLower] at h
    omega
  upperDepth := by
    simp
    have h := F.upperDepth
    rw [F.boxUpper] at h
    omega
  inset k hk := by
    simp only [if_neg hk]
    have h := F.inset k hk
    omega

theorem trim_clearance (F : FatFaceFrame cell D) (d gap : ℕ) (hg : d + gap ≤ D) (j : Fin 3) :
    F.box.lower j + (gap : ℤ) ≤ (F.trim d gap hg).box.lower j ∧
      (F.trim d gap hg).box.upper j + (gap : ℤ) ≤ F.box.upper j := by
  by_cases hj : j = F.axis
  · subst j
    have hl : (F.trim d gap hg).box.lower F.axis = F.level - (d : ℤ) :=
      (F.trim d gap hg).boxLower
    have hu : (F.trim d gap hg).box.upper F.axis = F.level + (d : ℤ) :=
      (F.trim d gap hg).boxUpper
    rw [hl, hu, F.boxLower, F.boxUpper]
    omega
  · simp only [trim, if_neg hj]
    omega

theorem trim_tangent_width (F : FatFaceFrame cell D) (d gap : ℕ) (hg : d + gap ≤ D)
    {j : Fin 3} (hj : j ≠ F.axis) :
    (F.trim d gap hg).box.upper j - (F.trim d gap hg).box.lower j =
      F.box.upper j - F.box.lower j - 2 * (gap : ℤ) := by
  simp only [trim, if_neg hj]
  ring

end FatFaceFrame

def OrientedFatFaceFrame.trim {V : Type*} {cell : V → HalfOpenLatticeBox 3} {D : ℕ} {u v : V}
    (W : OrientedFatFaceFrame cell D u v) (d gap : ℕ) (h : d + gap ≤ D) :
    OrientedFatFaceFrame cell d u v :=
  ⟨W.frame.trim d gap h, W.incident⟩



/-- Two disjoint outer frames give twice the internal margin between
any enclosed carriers. -/
theorem separatedBy_of_disjoint_margin_boxes {d : ℕ} {A B F G : HalfOpenLatticeBox d}
    (g : ℕ) (hA : ∀ j, A.lower j < A.upper j) (hB : ∀ j, B.lower j < B.upper j)
    (hFA : ∀ j, F.lower j + (g : ℤ) ≤ A.lower j ∧ A.upper j + (g : ℤ) ≤ F.upper j)
    (hGB : ∀ j, G.lower j + (g : ℤ) ≤ B.lower j ∧ B.upper j + (g : ℤ) ≤ G.upper j)
    (hd : Disjoint F.cells G.cells) :
    A.SeparatedBy B (2 * (g : ℤ)) := by
  have hF (j : Fin d) : F.lower j < F.upper j := by have := hA j; have := hFA j; omega
  have hG (j : Fin d) : G.lower j < G.upper j := by have := hB j; have := hGB j; omega
  obtain ⟨i, hl | hr⟩ := HalfOpenLatticeBox.separatedBy_zero_of_cells_disjoint hF hG hd
  · exact ⟨i, Or.inl (by have := hFA i; have := hGB i; omega)⟩
  · exact ⟨i, Or.inr (by have := hFA i; have := hGB i; omega)⟩

end ContinuousRectangleTilings


