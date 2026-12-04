-- Prove2me | Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
-- name    : RectangleTilingsNetworkAnnularShell
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:23:46.955688+00:00
-- url     : https://prove2.me/theorems/ea91578b-3057-515c-a0cb-1ede8b925cb8
-- title:
--   RectangleTilingsNetworkAnnularShell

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
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Annular room shells with removed face arms

The 3-by-3-by-3 partition leaves an edge-and-corner scaffold.
Any retained arm attaches to this scaffold. Every step crosses a full
transverse face of the literal half-open cells.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

abbrev AnnularRoomIndex := Fin 3 → Option Bool

def annularArmIndex (i : Fin 3) (side : Bool) : AnnularRoomIndex :=
  Function.update (fun _ => none) i (some side)

def annularRoomArms : Finset AnnularRoomIndex :=
  (Finset.univ : Finset (Fin 3 × Bool)).image (fun p => annularArmIndex p.1 p.2)

theorem mem_annularRoomArms {c : AnnularRoomIndex} :
    c ∈ annularRoomArms ↔ ∃ i side, c = annularArmIndex i side := by
  simp only [annularRoomArms, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, p.2, hp.symm⟩
  · rintro ⟨i, side, rfl⟩
    exact ⟨(i, side), rfl⟩



def annularRetainedChoices (outer inner : HalfOpenLatticeBox 3)
    (removed : Finset AnnularRoomIndex) : Finset AnnularRoomIndex :=
  annularGridChoices outer inner \ removed

abbrev AnnularRetainedRoom (outer inner : HalfOpenLatticeBox 3)
    (removed : Finset AnnularRoomIndex) := ↥(annularRetainedChoices outer inner removed)

def annularRetainedAdjacent (outer inner : HalfOpenLatticeBox 3)
    (removed : Finset AnnularRoomIndex) (u v : AnnularRoomIndex) : Prop :=
  (u ∈ annularRetainedChoices outer inner removed ∧ v ∈ annularRetainedChoices outer inner removed) ∧
    AnnularGridAdjacent outer inner u v



abbrev AnnularRoomMargins (outer inner : HalfOpenLatticeBox 3) (g : ℤ) : Prop :=
  ∀ i c, g ≤ (annularGridInterval outer inner i c).2 - (annularGridInterval outer inner i c).1

theorem AnnularRoomMargins.nested {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 ≤ g) : inner.IsNestedIn outer := by
  intro i
  have h₁ := hfat i (some false)
  have h₂ := hfat i none
  have h₃ := hfat i (some true)
  simp only [annularGridInterval] at h₁ h₂ h₃
  omega



 theorem room_valid_of_active {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g) {c : AnnularRoomIndex}
    (h : ∃ i, c i ≠ none) : AnnularGridValid outer inner c := by
  refine ⟨fun i => ?_, h⟩
  have hi := hfat i (c i)
  change (annularGridInterval outer inner i (c i)).1 < (annularGridInterval outer inner i (c i)).2
  omega





 def room_corner (c : AnnularRoomIndex) : AnnularRoomIndex :=
  fun i => some ((c i).getD false)











theorem annularRoomArms_subset_choices {outer inner : HalfOpenLatticeBox 3} {g : ℤ}
    (hfat : AnnularRoomMargins outer inner g) (hg : 0 < g) :
    annularRoomArms ⊆ annularGridChoices outer inner := by
  intro c hc
  obtain ⟨i, s, rfl⟩ := mem_annularRoomArms.mp hc
  exact (mem_annularGridChoices outer inner _).mpr (room_valid_of_active hfat hg
    ⟨i, by simp [annularArmIndex]⟩)







theorem annularRetainedCells_cover {outer inner : HalfOpenLatticeBox 3}
    (hnest : inner.IsNestedIn outer) {removed : Finset AnnularRoomIndex}
    (hremoved : removed ⊆ annularGridChoices outer inner) :
    (annularRetainedChoices outer inner removed).biUnion
        (fun c => (annularGridCell outer inner c).finsetCells) =
      (outer.finsetCells \ inner.finsetCells) \
        removed.biUnion (fun c => (annularGridCell outer inner c).finsetCells) := by
  classical
  rw [← annularGridCells_cover hnest]
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, annularRetainedChoices]
  constructor
  · rintro ⟨c, ⟨hc, hc'⟩, hz⟩
    refine ⟨⟨c, hc, hz⟩, ?_⟩
    rintro ⟨e, he, hze⟩
    by_cases h : c = e
    · exact hc' (h.symm ▸ he)
    · exact Finset.disjoint_left.mp (annularGridCells_pairwiseDisjoint hnest hc (hremoved he) h) hz hze
  · rintro ⟨⟨c, hc, hz⟩, hr⟩
    exact ⟨c, ⟨hc, fun h => hr ⟨c, h, hz⟩⟩, hz⟩

namespace AnnularRetainedRoom

variable {outer inner : HalfOpenLatticeBox 3} {removed : Finset AnnularRoomIndex}

def cell (u : AnnularRetainedRoom outer inner removed) : HalfOpenLatticeBox 3 :=
  annularGridCell outer inner u.val

def Adjacent (u v : AnnularRetainedRoom outer inner removed) : Prop :=
  AnnularGridAdjacent outer inner u.val v.val













theorem cover (hnest : inner.IsNestedIn outer)
    (hremoved : removed ⊆ annularGridChoices outer inner) :
    (Finset.univ : Finset (AnnularRetainedRoom outer inner removed)).biUnion
        (fun c => c.cell.finsetCells) =
      (outer.finsetCells \ inner.finsetCells) \
        removed.biUnion (fun c => (annularGridCell outer inner c).finsetCells) := by
  rw [← annularRetainedCells_cover hnest hremoved]
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, hz⟩ => ⟨c.val, c.property, hz⟩, fun ⟨c, h, hz⟩ => ⟨⟨c, h⟩, hz⟩⟩

end AnnularRetainedRoom

/-- A rectangular face contact with lower bounds for both lengths of the
transverse intersection, allowing unequal faces. -/
def FatRectangularFaceAdjacent (g : ℤ) (A B : HalfOpenLatticeBox 3) : Prop :=
  ∃ i, (A.upper i = B.lower i ∨ B.upper i = A.lower i) ∧
    ∀ j ≠ i, g ≤ min (A.upper j) (B.upper j) - max (A.lower j) (B.lower j)

theorem fatRectangularFaceAdjacent_symm (g : ℤ) : Symmetric (FatRectangularFaceAdjacent g) := by
  rintro A B ⟨i, hFace, hWidth⟩
  exact ⟨i, hFace.symm, fun j hj => by simpa only [min_comm, max_comm] using hWidth j hj⟩







private def literalFatContactFrame {V : Type} (cell : V → HalfOpenLatticeBox 3) (D : ℕ)
    (u v : V) (i : Fin 3) (hContact : (cell u).upper i = (cell v).lower i)
    (hU : (D : ℤ) ≤ (cell u).upper i - (cell u).lower i)
    (hV : (D : ℤ) ≤ (cell v).upper i - (cell v).lower i) : FatFaceFrame cell D where
  lowerCell := u
  upperCell := v
  axis := i
  level := (cell u).upper i
  box := ⟨fun j => if j = i then (cell u).upper i - D
            else max ((cell u).lower j) ((cell v).lower j) + D,
          fun j => if j = i then (cell u).upper i + D
            else min ((cell u).upper j) ((cell v).upper j) - D⟩
  lowerFace := rfl
  upperFace := hContact.symm
  boxLower := by simp
  boxUpper := by simp
  lowerDepth := by
    change (cell u).lower i ≤ (if i = i then (cell u).upper i - (D : ℤ)
      else max ((cell u).lower i) ((cell v).lower i) + D)
    rw [if_pos rfl]
    omega
  upperDepth := by
    change (if i = i then (cell u).upper i + (D : ℤ)
      else min ((cell u).upper i) ((cell v).upper i) - D) ≤ (cell v).upper i
    rw [if_pos rfl]
    omega
  inset := by
    intro j hj
    simp only [if_neg hj]
    have l₁ := le_max_left ((cell u).lower j) ((cell v).lower j)
    have l₂ := le_max_right ((cell u).lower j) ((cell v).lower j)
    have h₁ := min_le_left ((cell u).upper j) ((cell v).upper j)
    have h₂ := min_le_right ((cell u).upper j) ((cell v).upper j)
    omega

/-- An actual fat contact supplies exactly the oriented frame used by the
connected-complex tiling theorem. Its inset removes only two strip depths. -/
theorem exists_orientedFatFaceFrame_of_contact {V : Type}
    (cell : V → HalfOpenLatticeBox 3) (D : ℕ) (g : ℤ) {u v : V}
    (h : FatRectangularFaceAdjacent g (cell u) (cell v))
    (hWidth : ∀ j, (D : ℤ) ≤ (cell u).upper j - (cell u).lower j ∧
      (D : ℤ) ≤ (cell v).upper j - (cell v).lower j) :
    ∃ F : OrientedFatFaceFrame cell D u v, ∀ j ≠ F.frame.axis,
      g - 2 * (D : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j := by
  obtain ⟨i, hFace, hw⟩ := h
  rcases hFace with h | h
  · let A := literalFatContactFrame cell D u v i h (hWidth i).1 (hWidth i).2
    refine ⟨⟨A, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro j hj
    have hji : j ≠ i := hj
    have h := hw j hji
    change g - 2 * (D : ℤ) ≤ A.box.upper j - A.box.lower j
    simp only [A, literalFatContactFrame, if_neg hji]
    omega
  · let A := literalFatContactFrame cell D v u i h (hWidth i).2 (hWidth i).1
    refine ⟨⟨A, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    intro j hj
    have hji : j ≠ i := hj
    have h := hw j hji
    change g - 2 * (D : ℤ) ≤ A.box.upper j - A.box.lower j
    simp only [A, literalFatContactFrame, if_neg hji]
    rw [min_comm ((cell v).upper j) ((cell u).upper j), max_comm ((cell v).lower j) ((cell u).lower j)]
    omega

namespace PrivateWireSpec













end PrivateWireSpec





















end ContinuousRectangleTilings


