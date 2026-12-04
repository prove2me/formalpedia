-- Prove2me | Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
-- name    : RectangleTilingsCohortCoreCover
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:27:02.739035+00:00
-- url     : https://prove2.me/theorems/6a04621c-95f2-5ae1-9ecf-be664fd5656a
-- title:
--   RectangleTilingsCohortCoreCover

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_52.hex_f7.Def_RectangleTilingsNetworkPeriodNeutral
import Definitions.hex_b6.hex_b1.Def_RectangleTilingsCohortTerminalMatching
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree

/-! Periodic base pieces of the actual lower part of a cohort converter. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedArray

/-- A literal disjoint cover by fat rectangles, each periodic in two base axes. -/
structure CohortCoreCover (M width : ℕ) (U : Finset (Site 3)) where
  count : ℕ
  box : Fin count → HalfOpenLatticeBox 3
  fat : ∀ t j, (width : ℤ) ≤ (box t).upper j - (box t).lower j
  periodic : ∀ t, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (box t).upper j - (box t).lower j
  disjoint : Pairwise (fun t s => Disjoint (box t).finsetCells (box s).finsetCells)
  cover : (Finset.univ.biUnion fun t => (box t).finsetCells) = U

namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)}

def weakenWidth (C : CohortCoreCover M width U) {width' : ℕ} (h : width' ≤ width) :
    CohortCoreCover M width' U :=
  { count := C.count
    box := C.box
    fat := fun t j => (Int.ofNat_le.mpr h).trans (C.fat t j)
    periodic := C.periodic
    disjoint := C.disjoint
    cover := C.cover }

def ofIndexed {ι : Type*} [Fintype ι] (B : ι → HalfOpenLatticeBox 3)
    (hFat : ∀ t j, (width : ℤ) ≤ (B t).upper j - (B t).lower j)
    (hPeriod : ∀ t, ∃ free : Fin 3, ∀ j ≠ free, (M : ℤ) ∣ (B t).upper j - (B t).lower j)
    (hDisj : Pairwise (fun t s => Disjoint (B t).finsetCells (B s).finsetCells))
    (hCover : (Finset.univ.biUnion fun t => (B t).finsetCells) = U) : CohortCoreCover M width U := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, B ∘ e, fun t => hFat (e t), fun t => hPeriod (e t), ?_, ?_⟩
  · intro a b h
    exact hDisj (fun h' => h (e.injective h'))
  · rw [← hCover]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨t, ht⟩ => ⟨e t, ht⟩, fun ⟨t, ht⟩ => ⟨e.symm t, by simpa using ht⟩⟩

theorem box_subset (C : CohortCoreCover M width U) (t : Fin C.count) : (C.box t).finsetCells ⊆ U := by
  intro u hu
  have hm : u ∈ Finset.univ.biUnion (fun t => (C.box t).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hu⟩
  exact C.cover ▸ hm

def union {V : Finset (Site 3)} (C : CohortCoreCover M width U) (D : CohortCoreCover M width V)
    (hUV : Disjoint U V) : CohortCoreCover M width (U ∪ V) := by
  let B : Fin C.count ⊕ Fin D.count → HalfOpenLatticeBox 3 := Sum.elim C.box D.box
  apply ofIndexed B
  · intro t
    rcases t with a | b
    · exact C.fat a
    · exact D.fat b
  · intro t
    rcases t with a | b
    · exact C.periodic a
    · exact D.periodic b
  · intro t s h
    rcases t with a | b <;> rcases s with c | d
    · exact C.disjoint (fun e => h (congrArg Sum.inl e))
    · exact hUV.mono (C.box_subset a) (D.box_subset d)
    · exact hUV.symm.mono (D.box_subset b) (C.box_subset c)
    · exact D.disjoint (fun e => h (congrArg Sum.inr e))
  · apply Eq.trans _ (congrArg₂ (· ∪ ·) C.cover D.cover)
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨t, ht⟩
      rcases t with a | b
      · exact Or.inl ⟨a, ht⟩
      · exact Or.inr ⟨b, ht⟩
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨.inl a, ha⟩
      · exact ⟨.inr b, hb⟩





end CohortCoreCover

def ProtectedNetworkLayout.innerCohortCoreCover
    {V E : Type} [Fintype V] [Fintype E] {g : ℤ} (L : ProtectedNetworkLayout V E g)
    (hg : 0 < g) {M width : ℕ} (hWidth : (width : ℤ) ≤ g)
    (hRoom : ∀ v j, (M : ℤ) ∣ (L.roomCore v).upper j - (L.roomCore v).lower j)
    (hLink : ∀ e j, j ≠ L.axis e → (M : ℤ) ∣ (L.corridorCore e).upper j - (L.corridorCore e).lower j) :
    CohortCoreCover M width L.innerNetwork :=
  CohortCoreCover.ofIndexed L.innerBox (fun t j => hWidth.trans (L.innerCell_width t j))
    (L.innerCell_two_periodicSides M hRoom hLink) (L.innerBox_pairwiseDisjoint hg) L.innerNetwork_eq_biUnion.symm



def StraightCorridorShell.coreCohortCover {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {g : ℤ}
    (G : StraightCorridorShell outer core axis g) {M width : ℕ} (hWidth : (width : ℤ) ≤ g)
    (hM : ∀ j ≠ axis, (M : ℤ) ∣ core.upper j - core.lower j) :
    CohortCoreCover M width core.finsetCells :=
  CohortCoreCover.ofIndexed (fun _ : Unit => core)
    (fun _ j => hWidth.trans (by
      by_cases hj : j = axis
      · subst j
        rw [G.lower_end, G.upper_end]
        exact G.length
      · exact G.transverse j hj none))
    (fun _ => ⟨axis, hM⟩) (fun a b h => (h (Subsingleton.elim a b)).elim)
    (by simp)





end ContinuousRectangleTilings


