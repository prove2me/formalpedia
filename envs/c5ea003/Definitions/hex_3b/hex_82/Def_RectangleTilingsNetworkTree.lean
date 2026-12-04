-- Prove2me | Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
-- name    : RectangleTilingsNetworkTree
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:25:01.27095+00:00
-- url     : https://prove2.me/theorems/3b8297dc-aad4-5288-8902-9fb93a891a37
-- title:
--   RectangleTilingsNetworkTree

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid

/-!
# A finite protected network of rooms and straight links

The disjoint primitive boxes have a literal inner network and a
protective shell. Matching profiles provide the face contacts, and
a finite connected room graph assembles those contacts globally.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

structure ProtectedNetworkLayout (V E : Type) (g : ℤ) where
  room : V → HalfOpenLatticeBox 3
  roomCore : V → HalfOpenLatticeBox 3
  arms : V → Finset AnnularRoomIndex
  corridor : E → HalfOpenLatticeBox 3
  corridorCore : E → HalfOpenLatticeBox 3
  axis : E → Fin 3
  left : E → V
  right : E → V
  roomMargins : ∀ v, AnnularRoomMargins (room v) (roomCore v) g
  arms_valid : ∀ v, arms v ⊆ annularRoomArms
  corridorShell : ∀ e, StraightCorridorShell (corridor e) (corridorCore e) (axis e) g
  leftProfile : ∀ e, CorridorRoomProfile (corridor e) (corridorCore e)
    (room (left e)) (roomCore (left e)) (axis e) true
  rightProfile : ∀ e, CorridorRoomProfile (corridor e) (corridorCore e)
    (room (right e)) (roomCore (right e)) (axis e) false
  left_arm : ∀ e, annularArmIndex (axis e) true ∈ arms (left e)
  right_arm : ∀ e, annularArmIndex (axis e) false ∈ arms (right e)
  outer_disjoint : Pairwise fun u v : V ⊕ E =>
    Disjoint ((Sum.elim room corridor u).finsetCells) ((Sum.elim room corridor v).finsetCells)

namespace ProtectedNetworkLayout

variable {V E : Type} {g : ℤ} (L : ProtectedNetworkLayout V E g)

def outerBox : (V ⊕ E) → HalfOpenLatticeBox 3 := Sum.elim L.room L.corridor

def roomAdjacent (v w : V) : Prop :=
  ∃ e, (L.left e = v ∧ L.right e = w) ∨ (L.left e = w ∧ L.right e = v)



def ShellChoice : (V ⊕ E) → Type
  | .inl v => AnnularRetainedRoom (L.room v) (L.roomCore v) (L.arms v)
  | .inr e => ↥(annularGridChoices (L.corridor e) (L.corridorCore e))

instance (p : V ⊕ E) : Fintype (L.ShellChoice p) := by
  cases p <;> dsimp [ShellChoice] <;> infer_instance

abbrev ShellSlot := Σ p : V ⊕ E, L.ShellChoice p

def shellBoxAt (p : V ⊕ E) : L.ShellChoice p → HalfOpenLatticeBox 3 :=
  match p with
  | .inl _ => fun c => c.cell
  | .inr e => fun c => annularGridCell (L.corridor e) (L.corridorCore e) c.val

def shellBox (s : L.ShellSlot) : HalfOpenLatticeBox 3 := L.shellBoxAt s.1 s.2





def innerPiece : V ⊕ E → Finset (Site 3)
  | .inl v => roomInnerNetwork (L.room v) (L.roomCore v) (L.arms v)
  | .inr e => (L.corridorCore e).finsetCells

def shellPiece (p : V ⊕ E) : Finset (Site 3) :=
  Finset.univ.biUnion (fun s : L.ShellChoice p => (L.shellBoxAt p s).finsetCells)

private theorem univ_subtype_cell_union {I A : Type*} [DecidableEq A] (s : Finset I) (f : I → Finset A) :
    (Finset.univ : Finset ↥s).biUnion (fun a => f a.val) = s.biUnion f := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ => ⟨a.val, a.property, ha⟩, fun ⟨a, ha, hu⟩ => ⟨⟨a, ha⟩, hu⟩⟩

/-- Exact partition of each primitive on the same literal layout. -/
theorem piece_partition (hg : 0 < g) (p : V ⊕ E) :
    Disjoint (L.shellPiece p) (L.innerPiece p) ∧ L.shellPiece p ∪ L.innerPiece p = (L.outerBox p).finsetCells := by
  cases p with
  | inl v => exact retainedRoom_partition_innerNetwork (L.roomMargins v) hg (L.arms_valid v)
  | inr e =>
    change Disjoint ((Finset.univ : Finset ↥(annularGridChoices (L.corridor e) (L.corridorCore e))).biUnion
      (fun a => (annularGridCell (L.corridor e) (L.corridorCore e) a.val).finsetCells))
      (L.corridorCore e).finsetCells ∧
      ((Finset.univ : Finset ↥(annularGridChoices (L.corridor e) (L.corridorCore e))).biUnion
      (fun a => (annularGridCell (L.corridor e) (L.corridorCore e) a.val).finsetCells)) ∪
        (L.corridorCore e).finsetCells = (L.corridor e).finsetCells
    rw [univ_subtype_cell_union (annularGridChoices (L.corridor e) (L.corridorCore e))
      (fun a => (annularGridCell (L.corridor e) (L.corridorCore e) a).finsetCells)]
    exact (L.corridorShell e).partition hg.le

theorem innerPiece_subset_outer (hg : 0 < g) (p : V ⊕ E) :
    L.innerPiece p ⊆ (L.outerBox p).finsetCells :=
  (L.piece_partition hg p).2 ▸ Finset.subset_union_right



























def InnerChoice : (V ⊕ E) → Type
  | .inl v => Option ↥(L.arms v)
  | .inr _ => Unit

instance (p : V ⊕ E) : Fintype (L.InnerChoice p) := by
  cases p <;> dsimp [InnerChoice] <;> infer_instance

abbrev InnerSlot := Σ p : V ⊕ E, L.InnerChoice p

def innerBoxAt (p : V ⊕ E) : L.InnerChoice p → HalfOpenLatticeBox 3 :=
  match p with
  | .inl v => fun c => match c with
    | none => L.roomCore v
    | some a => annularGridCell (L.room v) (L.roomCore v) a.val
  | .inr e => fun _ => L.corridorCore e

def innerBox (s : L.InnerSlot) : HalfOpenLatticeBox 3 := L.innerBoxAt s.1 s.2

theorem innerPiece_eq_biUnion (p : V ⊕ E) :
    L.innerPiece p = Finset.univ.biUnion (fun a : L.InnerChoice p => (L.innerBoxAt p a).finsetCells) := by
  cases p with
  | inl v =>
    change roomInnerNetwork (L.room v) (L.roomCore v) (L.arms v) =
      (Finset.univ : Finset (Option ↥(L.arms v))).biUnion (fun a => (L.innerBoxAt (.inl v) a).finsetCells)
    ext u
    simp only [roomInnerNetwork, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (hu | ⟨c, hc, hu⟩)
      · exact ⟨none, hu⟩
      · exact ⟨some ⟨c, hc⟩, hu⟩
    · rintro ⟨c | c, hu⟩
      · exact Or.inl hu
      · exact Or.inr ⟨c.val, c.property, hu⟩
  | inr e =>
    change (L.corridorCore e).finsetCells =
      (Finset.univ : Finset Unit).biUnion (fun _ => (L.corridorCore e).finsetCells)
    simp

theorem innerBox_subset_piece (p : V ⊕ E) (s : L.InnerChoice p) :
    (L.innerBoxAt p s).finsetCells ⊆ L.innerPiece p := by
  rw [L.innerPiece_eq_biUnion p]
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hu⟩

private theorem arm_disjoint_centre (hg : 0 < g) (v : V) (a : ↥(L.arms v)) :
    Disjoint (annularGridCell (L.room v) (L.roomCore v) a.val).finsetCells (L.roomCore v).finsetCells := by
  have ha := annularRoomArms_subset_choices (L.roomMargins v) hg (L.arms_valid v a.property)
  apply Finset.disjoint_left.mpr
  intro u hu hc
  have h : u ∈ (annularGridChoices (L.room v) (L.roomCore v)).biUnion
      (fun c => (annularGridCell (L.room v) (L.roomCore v) c).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨a.val, ha, hu⟩
  rw [annularGridCells_cover ((L.roomMargins v).nested hg.le)] at h
  exact (Finset.mem_sdiff.mp h).2 hc

theorem innerBox_pairwiseDisjoint (hg : 0 < g) :
    Pairwise fun a b : L.InnerSlot => Disjoint (L.innerBox a).finsetCells (L.innerBox b).finsetCells := by
  intro a b hab
  rcases a with ⟨p, a⟩
  rcases b with ⟨q, b⟩
  by_cases hpq : p = q
  · subst q
    have hne : a ≠ b := fun he => hab (congrArg (fun x => (⟨p, x⟩ : L.InnerSlot)) he)
    cases p with
    | inr e =>
      change Unit at a b
      exact (hne (Subsingleton.elim a b)).elim
    | inl v =>
      change Option ↥(L.arms v) at a b
      rcases a with a | a <;> rcases b with b | b
      · exact (hne rfl).elim
      · exact (L.arm_disjoint_centre hg v b).symm
      · exact L.arm_disjoint_centre hg v a
      · have hArms := (L.arms_valid v).trans (annularRoomArms_subset_choices (L.roomMargins v) hg)
        exact annularGridCells_pairwiseDisjoint ((L.roomMargins v).nested hg.le)
          (hArms a.property) (hArms b.property) (fun he => hne (congrArg some (Subtype.ext he)))
  · exact (L.outer_disjoint hpq).mono ((L.innerBox_subset_piece p a).trans (L.innerPiece_subset_outer hg p))
      ((L.innerBox_subset_piece q b).trans (L.innerPiece_subset_outer hg q))

theorem innerCell_width (s : L.InnerSlot) (j : Fin 3) :
    g ≤ (L.innerBox s).upper j - (L.innerBox s).lower j := by
  rcases s with ⟨v | e, s⟩
  · change Option ↥(L.arms v) at s
    cases s with
    | none => exact L.roomMargins v j none
    | some a => exact L.roomMargins v j (a.val j)
  · have G := L.corridorShell e
    by_cases hj : j = L.axis e
    · subst j
      change g ≤ (L.corridorCore e).upper (L.axis e) - (L.corridorCore e).lower (L.axis e)
      rw [G.lower_end, G.upper_end]
      exact G.length
    · exact G.transverse j hj none

theorem innerCell_two_periodicSides (M : ℕ)
    (hRoom : ∀ v j, (M : ℤ) ∣ (L.roomCore v).upper j - (L.roomCore v).lower j)
    (hLink : ∀ e j, j ≠ L.axis e → (M : ℤ) ∣ (L.corridorCore e).upper j - (L.corridorCore e).lower j)
    (s : L.InnerSlot) :
    ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (L.innerBox s).upper j - (L.innerBox s).lower j := by
  rcases s with ⟨v | e, s⟩
  · change Option ↥(L.arms v) at s
    cases s with
    | none => exact ⟨0, fun j _ => hRoom v j⟩
    | some a =>
      obtain ⟨i, side, ha⟩ := mem_annularRoomArms.mp (L.arms_valid v a.property)
      refine ⟨i, fun j hj => ?_⟩
      change (M : ℤ) ∣ (annularGridInterval (L.room v) (L.roomCore v) j (a.val j)).2 -
        (annularGridInterval (L.room v) (L.roomCore v) j (a.val j)).1
      rw [ha]
      simpa only [annularArmIndex, Function.update_of_ne hj, annularGridInterval] using hRoom v j
  · exact ⟨L.axis e, fun j hj => hLink e j hj⟩

def roomCoreSlot (v : V) : L.InnerSlot := ⟨.inl v, none⟩

def roomArmSlot (v : V) (c : ↥(L.arms v)) : L.InnerSlot := ⟨.inl v, some c⟩

def linkCoreSlot (e : E) : L.InnerSlot := ⟨.inr e, ()⟩

def innerAdj (a b : L.InnerSlot) : Prop := FatRectangularFaceAdjacent g (L.innerBox a) (L.innerBox b)









section Finite

variable [Fintype V] [Fintype E]

def arena : Finset (Site 3) :=
  Finset.univ.biUnion (fun p : V ⊕ E => (L.outerBox p).finsetCells)

def innerNetwork : Finset (Site 3) := Finset.univ.biUnion L.innerPiece

def outerShell : Finset (Site 3) :=
  Finset.univ.biUnion (fun s : L.ShellSlot => (L.shellBox s).finsetCells)

 theorem biUnion_univ_sigma {I A : Type*} {S : I → Type*}
    [Fintype I] [∀ i, Fintype (S i)] [DecidableEq A] (F : (Σ i, S i) → Finset A) :
    Finset.univ.biUnion F = Finset.univ.biUnion (fun i => Finset.univ.biUnion (fun s => F ⟨i, s⟩)) := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨i, s⟩, h⟩ => ⟨i, s, h⟩, fun ⟨i, s, h⟩ => ⟨⟨i, s⟩, h⟩⟩



theorem innerNetwork_eq_biUnion :
    L.innerNetwork = Finset.univ.biUnion (fun s : L.InnerSlot => (L.innerBox s).finsetCells) := by
  symm
  rw [biUnion_univ_sigma]
  apply Finset.biUnion_congr rfl
  intro p _
  exact (L.innerPiece_eq_biUnion p).symm









end Finite



end ProtectedNetworkLayout



end ContinuousRectangleTilings


