-- Prove2me | Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
-- name    : RectangleTilingsPrivateWires
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:29.158012+00:00
-- url     : https://prove2.me/theorems/60e0c6c4-8dd3-5804-9128-d50f5474d013
-- title:
--   RectangleTilingsPrivateWires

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
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Disjoint private wires in a three-dimensional grid

Keep endpoint columns in the plane `y = 0`. Each wire takes one step into
`y = 1` at its private connection height, where its horizontal segment
can pass over any foreign column label.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Coordinates in the local wiring chart. -/
def wireSite (x y z : ℤ) : Site 3 := ![x, y, z]

@[simp] theorem wireSite_x (x y z : ℤ) : wireSite x y z 0 = x := rfl
@[simp] theorem wireSite_y (x y z : ℤ) : wireSite x y z 1 = y := rfl
@[simp] theorem wireSite_z (x y z : ℤ) : wireSite x y z 2 = z := rfl

private theorem wireSite_coords (p : Site 3) : wireSite (p 0) (p 1) (p 2) = p := by
  funext i
  fin_cases i <;> rfl

/-- A finite column in the reserved plane `y = 0`. -/
def privateWireColumn (x bottom top : ℤ) : Finset (Site 3) :=
  (Finset.Icc bottom top).image (fun z => wireSite x 0 z)

@[simp] theorem mem_privateWireColumn (x bottom top : ℤ) (p : Site 3) :
    p ∈ privateWireColumn x bottom top ↔
      p 0 = x ∧ p 1 = 0 ∧ bottom ≤ p 2 ∧ p 2 ≤ top := by
  unfold privateWireColumn
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨rfl, rfl, (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2⟩
  · rintro ⟨hx, hy, hlo, hhi⟩
    refine ⟨p 2, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, ?_⟩
    rw [← hx, ← hy, wireSite_coords]







namespace PrivateWireSpec

























end PrivateWireSpec

/-- Unit face adjacency in the wiring grid. -/
def WireGridAdjacent (p q : Site 3) : Prop :=
  ∃ i, (p i + 1 = q i ∨ q i + 1 = p i) ∧ ∀ j ≠ i, p j = q j

theorem WireGridAdjacent.symm {p q : Site 3} (h : WireGridAdjacent p q) : WireGridAdjacent q p := by
  obtain ⟨i, hi, hj⟩ := h
  exact ⟨i, hi.symm, fun j hji => (hj j hji).symm⟩















namespace PrivateWireSpec







end PrivateWireSpec







/-- The actual half-open block for one abstract grid cell under an
arbitrary strictly monotone, possibly nonuniform coordinate mesh. -/
def wireGridBlock (φ : Fin 3 → ℤ → ℤ) (p : Site 3) : HalfOpenLatticeBox 3 :=
  stretchedLatticeBox φ ⟨p, fun i => p i + 1⟩





theorem wireGridBlock_cells_disjoint (φ : Fin 3 → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) {p q : Site 3} (hpq : p ≠ q) :
    Disjoint (wireGridBlock φ p).cells (wireGridBlock φ q).cells := by
  have h : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hpq (funext h)
  obtain ⟨i, hi⟩ := h
  apply Set.disjoint_left.mpr
  intro u hp hq
  have hp' : φ i (p i) ≤ u i ∧ u i < φ i (p i + 1) := hp i
  have hq' : φ i (q i) ≤ u i ∧ u i < φ i (q i + 1) := hq i
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have he := (hmono i).monotone (show p i + 1 ≤ q i by omega)
    omega
  · have he := (hmono i).monotone (show q i + 1 ≤ p i by omega)
    omega













def wireGridLiftCells (φ : Fin 3 → ℤ → ℤ) (U : Finset (Site 3)) : Finset (Site 3) :=
  U.biUnion fun p => (wireGridBlock φ p).finsetCells

theorem wireGridLiftCells_disjoint (φ : Fin 3 → ℤ → ℤ) (hmono : ∀ i, StrictMono (φ i))
    {U V : Finset (Site 3)} (hdisj : Disjoint U V) :
    Disjoint (wireGridLiftCells φ U) (wireGridLiftCells φ V) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.mp hv
  have hpq : p ≠ q := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj hp hq
  exact Set.disjoint_left.mp (wireGridBlock_cells_disjoint φ hmono hpq)
    ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hpu)
    ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hqu)

namespace PrivateWireSpec











end PrivateWireSpec



end ContinuousRectangleTilings


