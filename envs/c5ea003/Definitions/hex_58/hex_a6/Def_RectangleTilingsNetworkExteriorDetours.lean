-- Prove2me | Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
-- name    : RectangleTilingsNetworkExteriorDetours
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:25:11.284481+00:00
-- url     : https://prove2.me/theorems/58a69e82-00ec-5876-a2f1-57ac68744ac2
-- title:
--   RectangleTilingsNetworkExteriorDetours

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Exterior detours for finite protected networks

A connected collar containing all exposed neighbours of a removed
piece preserves connectivity. For a straight corridor this collar is
the actual eight-box annulus. Its only uncovered exit sites lie
in the two literal end windows.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

abbrev RegionPath {A : Type*} (adj : A → A → Prop) (U : Set A) :=
  Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ adj x y)

def RegionPathConnected {A : Type*} (adj : A → A → Prop) (U : Set A) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → y ∈ U → RegionPath adj U x y

theorem regionPath_mono {A : Type*} {adj : A → A → Prop} {U V : Set A} {x y : A}
    (h : RegionPath adj U x y) (hUV : U ⊆ V) : RegionPath adj V x y :=
  h.mono fun _ _ hstep => ⟨hUV hstep.1, hUV hstep.2.1, hstep.2.2⟩

theorem regionPathConnected_sdiff_of_collar {A : Type*} {adj : A → A → Prop}
    {ambient obstacle collar : Set A} (hsymm : Symmetric adj)
    (hamb : RegionPathConnected adj ambient) (hcollar : RegionPathConnected adj collar)
    (hne : collar.Nonempty) (hsub : collar ⊆ ambient \ obstacle)
    (hfrontier : ∀ ⦃x y⦄, x ∈ ambient \ obstacle → y ∈ ambient → y ∈ obstacle →
      adj x y → x ∈ collar) :
    RegionPathConnected adj (ambient \ obstacle) := by
  classical
  obtain ⟨anchor, hanchor⟩ := hne
  let f (x : A) := if x ∈ obstacle then anchor else x
  have hstep (x y : A) (h : x ∈ ambient ∧ y ∈ ambient ∧ adj x y) :
      RegionPath adj (ambient \ obstacle) (f x) (f y) := by
    by_cases hx : x ∈ obstacle <;> by_cases hy : y ∈ obstacle
    · simp only [f, if_pos hx, if_pos hy]
      exact .refl
    · simp only [f, if_pos hx, if_neg hy]
      exact regionPath_mono (hcollar hanchor (hfrontier ⟨h.2.1, hy⟩ h.1 hx (hsymm h.2.2))) hsub
    · simp only [f, if_neg hx, if_pos hy]
      exact regionPath_mono (hcollar (hfrontier ⟨h.1, hx⟩ h.2.1 hy h.2.2) hanchor) hsub
    · simp only [f, if_neg hx, if_neg hy]
      exact .single ⟨⟨h.1, hx⟩, ⟨h.2.1, hy⟩, h.2.2⟩
  have hlift {x y : A} (h : RegionPath adj ambient x y) :
      RegionPath adj (ambient \ obstacle) (f x) (f y) := by
    induction h with
    | refl => exact .refl
    | tail _ hEdge ih => exact ih.trans (hstep _ _ hEdge)
  intro x y hx hy
  simpa only [f, if_neg hx.2, if_neg hy.2] using hlift (hamb hx.1 hy.1)

private theorem rectangular_face_segment (B : HalfOpenLatticeBox 3) (p : Site 3) (i : Fin 3)
    (hother : ∀ j ≠ i, B.lower j ≤ p j ∧ p j < B.upper j) {a b : ℤ}
    (ha : B.lower i ≤ a) (hb : b < B.upper i) (hab : a ≤ b) :
    RegionPath WireGridAdjacent B.cells (Function.update p i a) (Function.update p i b) := by
  have hmem (t : ℤ) (ht : a ≤ t) (ht' : t ≤ b) : Function.update p i t ∈ B.cells := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using And.intro (ha.trans ht) (lt_of_le_of_lt ht' hb)
    · simpa only [Function.update_of_ne hj] using hother j hj
  apply Int.leInduction (m := a) (motive := fun t _ => t ≤ b →
    RegionPath WireGridAdjacent B.cells (Function.update p i a) (Function.update p i t)) ?_ ?_ b hab le_rfl
  · exact fun _ => .refl
  · intro t hat ih htb
    have hadj : WireGridAdjacent (Function.update p i t) (Function.update p i (t + 1)) := by
      refine ⟨i, Or.inl (by simp), fun j hj => ?_⟩
      simp only [Function.update_of_ne hj]
    exact (ih (by omega)).tail ⟨hmem t hat (by omega), hmem (t + 1) (by omega) htb, hadj⟩

private theorem rectangular_change_coordinate (B : HalfOpenLatticeBox 3) {p : Site 3}
    (hp : p ∈ B.cells) (i : Fin 3) (t : ℤ) (ht : B.lower i ≤ t ∧ t < B.upper i) :
    RegionPath WireGridAdjacent B.cells p (Function.update p i t) := by
  have he : Function.update p i (p i) = p := Function.update_eq_self i p
  rcases le_total (p i) t with h | h
  · simpa only [he] using rectangular_face_segment B p i (fun j _ => hp j) (hp i).1 ht.2 h
  · have h' := rectangular_face_segment B p i (fun j _ => hp j) ht.1 (hp i).2 h
    have hrev : RegionPath WireGridAdjacent B.cells (Function.update p i (p i)) (Function.update p i t) :=
      Relation.ReflTransGen.symmetric (fun _ _ he' => ⟨he'.2.1, he'.1, he'.2.2.symm⟩) h'
    simpa only [he] using hrev

theorem HalfOpenLatticeBox.facePathConnected (B : HalfOpenLatticeBox 3) :
    RegionPathConnected WireGridAdjacent B.cells := by
  intro p q hp hq
  let p₁ := Function.update p 0 (q 0)
  let p₂ := Function.update p₁ 1 (q 1)
  have hmem (u : Site 3) (hu : u ∈ B.cells) (i : Fin 3) :
      Function.update u i (q i) ∈ B.cells := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hq i
    · simpa only [Function.update_of_ne hj] using hu j
  have h₁ := rectangular_change_coordinate B hp 0 (q 0) (hq 0)
  have h₂ := rectangular_change_coordinate B (hmem p hp 0) 1 (q 1) (hq 1)
  have h₃ := rectangular_change_coordinate B (hmem p₁ (hmem p hp 0) 1) 2 (q 2) (hq 2)
  have he : Function.update p₂ 2 (q 2) = q := by
    funext i
    fin_cases i <;> simp [p₂, p₁]
  exact he ▸ (h₁.trans (h₂.trans h₃))







namespace StraightCorridorShell

variable {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}







/-- The two axial slices that touch the core from beyond its normal ends. -/
def endSites (outer core : HalfOpenLatticeBox 3) (axis : Fin 3) : Set (Site 3) :=
  {p | (p axis = outer.lower axis - 1 ∨ p axis = outer.upper axis) ∧
    ∀ j ≠ axis, core.lower j ≤ p j ∧ p j < core.upper j}







end StraightCorridorShell

end ContinuousRectangleTilings


