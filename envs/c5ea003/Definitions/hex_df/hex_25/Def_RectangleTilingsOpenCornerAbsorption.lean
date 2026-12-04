-- Prove2me | Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
-- name    : RectangleTilingsOpenCornerAbsorption
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:57:42.627488+00:00
-- url     : https://prove2.me/theorems/df251e6a-ea69-5078-9d95-66ea00a0b7c6
-- title:
--   RectangleTilingsOpenCornerAbsorption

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-!
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def openCornerCoordinate (anchor : Site 3) (reverse : Fin 3 → Bool) (u : Site 3) : Site 3 :=
  fun j => if reverse j then anchor j - 1 - u j else u j - anchor j

def openCornerBox (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi : Site 3) : HalfOpenLatticeBox 3 :=
  ⟨fun j => if reverse j then anchor j - hi j else anchor j + lo j,
    fun j => if reverse j then anchor j - lo j else anchor j + hi j⟩

theorem mem_openCornerBox (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi u : Site 3) :
    u ∈ (openCornerBox anchor reverse lo hi).finsetCells ↔
      ∀ j, lo j ≤ openCornerCoordinate anchor reverse u j ∧ openCornerCoordinate anchor reverse u j < hi j := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff]
  apply forall_congr'
  intro j
  cases h : reverse j <;> simp [openCornerBox, openCornerCoordinate, h] <;> omega

theorem openCornerBox_width (anchor : Site 3) (reverse : Fin 3 → Bool) (lo hi : Site 3) (j : Fin 3) :
    (openCornerBox anchor reverse lo hi).upper j - (openCornerBox anchor reverse lo hi).lower j = hi j - lo j := by
  cases h : reverse j <;> simp [openCornerBox, h]

def openCornerRect (anchor : Site 3) (reverse : Fin 3 → Bool) (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ) :
    HalfOpenLatticeBox 3 :=
  openCornerBox anchor reverse ![x₁, y₁, z₁] ![x₂, y₂, z₂]

theorem mem_openCornerRect (anchor : Site 3) (reverse : Fin 3 → Bool) (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ) (u : Site 3) :
    u ∈ (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).finsetCells ↔
    let v := openCornerCoordinate anchor reverse u
    (x₁ ≤ v 0 ∧ v 0 < x₂) ∧ (y₁ ≤ v 1 ∧ v 1 < y₂) ∧ (z₁ ≤ v 2 ∧ v 2 < z₂) := by
  rw [openCornerRect, mem_openCornerBox]
  simp [Fin.forall_fin_succ]

structure OpenCornerArenas where
  footprint : HalfOpenLatticeBox 3
  carrier : HalfOpenLatticeBox 3
  fArena : HalfOpenLatticeBox 3
  gCell : Fin 2 → HalfOpenLatticeBox 3
  gPiece : Fin 2 → HalfOpenLatticeBox 3
  fArm : HalfOpenLatticeBox 3
  gArm : HalfOpenLatticeBox 3

def openCornerArenas (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ) : OpenCornerArenas where
  footprint := openCornerRect anchor reverse 0 (f 0) 0 (f 1) 0 (f 2)
  carrier := openCornerRect anchor reverse 0 (f 0) 0 (L 1) 0 (L 2)
  fArena := openCornerRect anchor reverse 0 (L 0) 0 (f 1) 0 (f 2)
  gCell := ![openCornerRect anchor reverse 0 (f 0) (f 1) ((L 1 : ℤ) + f 1) 0 (f 2),
    openCornerRect anchor reverse 0 (f 0) 0 (L 1) (f 2) (L 2)]
  gPiece := ![openCornerRect anchor reverse 0 (f 0) (f 1) (L 1) 0 (f 2),
    openCornerRect anchor reverse 0 (f 0) 0 (L 1) (f 2) (L 2)]
  fArm := openCornerRect anchor reverse (f 0) (L 0) 0 (f 1) 0 (f 2)
  gArm := openCornerRect anchor reverse 0 (f 0) (L 1) ((L 1 : ℤ) + f 1) 0 (f 2)

namespace OpenCornerArenas

def gArena (A : OpenCornerArenas) : Finset (Site 3) := (A.gCell 0).finsetCells ∪ (A.gCell 1).finsetCells

def gTerminal (A : OpenCornerArenas) : Finset (Site 3) := (A.gPiece 0).finsetCells ∪ (A.gPiece 1).finsetCells

def terminalBoxes (A : OpenCornerArenas) : Fin 3 → HalfOpenLatticeBox 3 :=
  ![A.footprint, A.gPiece 0, A.gPiece 1]

structure Partitions (A : OpenCornerArenas) : Prop where
  footprint_inCarrier : A.footprint.finsetCells ⊆ A.carrier.finsetCells
  gTerminal_eq : A.gTerminal = A.carrier.finsetCells \ A.footprint.finsetCells
  gPiece_disjoint : Disjoint (A.gPiece 0).finsetCells (A.gPiece 1).finsetCells
  gCell_disjoint : Disjoint (A.gCell 0).finsetCells (A.gCell 1).finsetCells
  fArena_split : A.footprint.finsetCells ∪ A.fArm.finsetCells = A.fArena.finsetCells
  fSplit_disjoint : Disjoint A.footprint.finsetCells A.fArm.finsetCells
  gArena_split : A.gTerminal ∪ A.gArm.finsetCells = A.gArena
  gSplit_disjoint : Disjoint A.gTerminal A.gArm.finsetCells
  arenas_disjoint : Disjoint A.fArena.finsetCells A.gArena







end OpenCornerArenas

/-- The exact open-corner formulas give the physical carrier, both
terminal decompositions, and all required disjointness. -/
theorem openCornerArenas_partitions (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (hL : ∀ j, f j ≤ L j) : (openCornerArenas anchor reverse f L).Partitions := by
  have hy : (f 1 : ℤ) ≤ L 1 := Int.ofNat_le.mpr (hL 1)
  have hz : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
  have hx : (f 0 : ℤ) ≤ L 0 := Int.ofNat_le.mpr (hL 0)
  have hy0 : (0 : ℤ) ≤ f 1 := Int.natCast_nonneg _
  constructor
  · intro u hu
    simp [openCornerArenas, mem_openCornerRect] at hu ⊢
    omega
  · ext u
    simp [OpenCornerArenas.gTerminal, openCornerArenas, Finset.mem_sdiff, mem_openCornerRect]
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [openCornerArenas, mem_openCornerRect] at hu hv
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [openCornerArenas, mem_openCornerRect] at hu hv
    omega
  · ext u
    simp [openCornerArenas, mem_openCornerRect]
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [openCornerArenas, mem_openCornerRect] at hu hv
    omega
  · ext u
    simp [OpenCornerArenas.gTerminal, OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect]
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [OpenCornerArenas.gTerminal, openCornerArenas, mem_openCornerRect] at hu hv
    omega
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    simp [OpenCornerArenas.gArena, openCornerArenas, mem_openCornerRect] at hu hv
    omega

def openCornerAnchor (F : HalfOpenLatticeBox 3) (reverse : Fin 3 → Bool) : Site 3 :=
  fun j => if reverse j then F.upper j else F.lower j

def openCornerReach (f L : Fin 3 → ℕ) : Fin 3 → ℕ := ![L 0, L 1 + f 1, L 2]

def openCornerHull (anchor : Site 3) (reverse : Fin 3 → Bool) (reach : Fin 3 → ℕ) : HalfOpenLatticeBox 3 :=
  openCornerBox anchor reverse 0 (fun j => (reach j : ℤ))









theorem openCornerRect_width (anchor : Site 3) (reverse : Fin 3 → Bool)
    (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ) (j : Fin 3) :
    (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).upper j -
      (openCornerRect anchor reverse x₁ x₂ y₁ y₂ z₁ z₂).lower j =
      (![x₂ - x₁, y₂ - y₁, z₂ - z₁] : Site 3) j := by
  rw [openCornerRect, openCornerBox_width]
  fin_cases j <;> rfl













def openCornerFWindow (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (off : Fin 3 → ℕ) (length : ℕ) : HalfOpenLatticeBox 3 :=
  openCornerRect anchor reverse (f 0) (L 0) (off 1) ((off 1 : ℤ) + length)
    (off 2) ((off 2 : ℤ) + length)

def openCornerGWindow (anchor : Site 3) (reverse : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (off : Fin 3 → ℕ) (length : ℕ) : HalfOpenLatticeBox 3 :=
  openCornerRect anchor reverse (off 0) ((off 0 : ℤ) + length) (L 1) ((L 1 : ℤ) + f 1)
    (off 2) ((off 2 : ℤ) + length)







/-- An ending hole contributes its F rectangle. A starting hole
contributes its two disjoint G rectangles. Empty holes contribute nothing. -/
def openCornerEndpointTags {ι : Type*} (ports : Finset ι)
    (level : ι → ℤ) (len : ι → ℕ) (z : ℤ) : Finset (ι × Fin 3) :=
  (ports.product Finset.univ).filter fun p =>
    0 < len p.1 ∧ if p.2 = 0 then level p.1 + (len p.1 : ℤ) = z else level p.1 = z













end ContinuousRectangleTilings


