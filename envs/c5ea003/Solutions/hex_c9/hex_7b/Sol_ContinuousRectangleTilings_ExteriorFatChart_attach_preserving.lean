-- Prove2me | solution 1 for ContinuousRectangleTilings.ExteriorFatChart.attach_preserving
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:01:01.502641+00:00
-- url     : https://prove2.me/submissions/2af58877-401f-4b25-b276-8a7aad4451b2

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
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Join exceptional local charts to a connected coarse exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings



namespace ExteriorFatChart

variable {fat : ℤ} {region : Finset (Site 3)}





/-- Each exceptional room keeps its independent cut levels. Only one
fat connection to a coarse cell is needed for each local chart. -/
theorem attach_preserving_p2mProof_49bedfa52bea {ι : Type*} [Fintype ι] (A : ExteriorFatChart fat region)
    (pieces : ι → Finset (Site 3)) (patch : ∀ p, ExteriorFatChart fat (pieces p))
    (hOuter : ∀ p, Disjoint region (pieces p))
    (hPair : Pairwise fun p q => Disjoint (pieces p) (pieces q))
    (hFace : ∀ p, ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) ((patch p).cell w)) :
    ∃ C : ExteriorFatChart fat (region ∪ Finset.univ.biUnion pieces),
      C.count = A.count + ∑ p : ι, (patch p).count ∧
      (∀ v : Fin A.count, ∃ w, C.cell w = A.cell v) ∧
      ∀ p (v : Fin (patch p).count), ∃ w, C.cell w = (patch p).cell v := by
  classical
  let ξ := Fin A.count ⊕ (Σ p, Fin (patch p).count)
  let box : ξ → HalfOpenLatticeBox 3 := Sum.elim A.cell (fun p => (patch p.1).cell p.2)
  let adj (a b : ξ) := FatRectangularFaceAdjacent fat (box a) (box b)
  let whole := region ∪ Finset.univ.biUnion pieces
  have hExact : Finset.univ.biUnion (fun a : ξ => (box a).finsetCells) = whole := by
    ext x
    simp only [whole, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      cases j with
      | inl v => exact Or.inl (A.cell_subset v hj)
      | inr s => exact Or.inr ⟨s.1, (patch s.1).cell_subset s.2 hj⟩
    · rintro (hx | ⟨p, hx⟩)
      · rw [← A.cover] at hx
        obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
        exact ⟨Sum.inl v, hv⟩
      · rw [← (patch p).cover] at hx
        obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
        exact ⟨Sum.inr ⟨p, v⟩, hv⟩
  have hD (p : ι) (v : Fin A.count) (w : Fin (patch p).count) : Disjoint (A.cell v).cells ((patch p).cell w).cells := by
    apply Set.disjoint_left.mpr
    intro x hx hw
    exact Finset.disjoint_left.mp (hOuter p) (A.cell_subset v ((A.cell v).mem_finsetCells_iff _ |>.mpr hx))
      ((patch p).cell_subset w (((patch p).cell w).mem_finsetCells_iff _ |>.mpr hw))
  have hDis : Pairwise (fun a b : ξ => Disjoint (box a).cells (box b).cells) := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact A.disjoint (fun h => hab (congrArg Sum.inl h))
      | inr b => exact hD b.1 a b.2
    | inr a =>
      cases b with
      | inl b => exact (hD a.1 b a.2).symm
      | inr b =>
        obtain ⟨p, v⟩ := a
        obtain ⟨q, w⟩ := b
        by_cases h : p = q
        · subst q
          exact (patch p).disjoint (fun he => hab (congrArg (fun v : Fin (patch p).count => (Sum.inr ⟨p, v⟩ : ξ)) he))
        · apply Set.disjoint_left.mpr
          intro x hx hy
          exact Finset.disjoint_left.mp (hPair h)
            ((patch p).cell_subset v (((patch p).cell v).mem_finsetCells_iff _ |>.mpr hx))
            ((patch q).cell_subset w (((patch q).cell w).mem_finsetCells_iff _ |>.mpr hy))
  have hWidth (a : ξ) (j : Fin 3) : fat ≤ (box a).upper j - (box a).lower j := by
    cases a with
    | inl a => exact A.width a j
    | inr a => exact (patch a.1).width a.2 j
  have hConn (x : ξ) : Relation.ReflTransGen adj (Sum.inl A.root) x := by
    have hOld (v : Fin A.count) : Relation.ReflTransGen adj (Sum.inl A.root) (Sum.inl v) :=
      Relation.ReflTransGen.lift Sum.inl (fun _ _ h => h) (A.connected v)
    cases x with
    | inl v => exact hOld v
    | inr x =>
      obtain ⟨p, v⟩ := x
      obtain ⟨w, s, hS⟩ := hFace p
      let inject (u : Fin (patch p).count) : ξ := Sum.inr ⟨p, u⟩
      have hLocal (u : Fin (patch p).count) : Relation.ReflTransGen adj (inject (patch p).root) (inject u) :=
        Relation.ReflTransGen.lift inject (fun _ _ h => h) ((patch p).connected u)
      have hBack := Relation.ReflTransGen.symmetric (fun _ _ h => fatRectangularFaceAdjacent_symm fat h) (hLocal s)
      have hEdge : adj (Sum.inl w) (inject s) := hS
      exact ((hOld w).tail hEdge).trans (hBack.trans (hLocal v))
  let n := Fintype.card ξ
  let e : Fin n ≃ ξ := (Fintype.equivFin ξ).symm
  let cell := box ∘ e
  refine ⟨⟨n, cell, e.symm (Sum.inl A.root), ?_, ?_, (fun v j => hWidth (e v) j), ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change (Finset.univ.biUnion fun v => (cell v).finsetCells) = whole
    rw [← hExact]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩,
      fun ⟨v, hv⟩ => ⟨e.symm v, by simpa only [cell, Function.comp_apply, Equiv.apply_symm_apply] using hv⟩⟩
  · exact fun _ _ h => hDis (e.injective.ne h)
  · intro v
    have hp : Relation.ReflTransGen (fun u v : Fin n => FatRectangularFaceAdjacent fat (cell u) (cell v))
        (e.symm (Sum.inl A.root)) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun x y h => by simpa only [cell, Function.comp_apply,
        Equiv.apply_symm_apply] using (show FatRectangularFaceAdjacent fat (box x) (box y) from h)) (hConn (e v))
    simpa only [Equiv.symm_apply_apply] using hp
  · simp [n, ξ, Fintype.card_sum, Fintype.card_sigma]
  · intro v
    exact ⟨e.symm (Sum.inl v), by simp only [cell, Function.comp_apply, Equiv.apply_symm_apply, box, Sum.elim_inl]⟩
  · intro p v
    exact ⟨e.symm (Sum.inr ⟨p, v⟩), by simp only [cell, Function.comp_apply, Equiv.apply_symm_apply, box, Sum.elim_inr]⟩



end ExteriorFatChart
end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ExteriorFatChart.attach_preserving_p2mProof_49bedfa52bea := @ContinuousRectangleTilings.ExteriorFatChart.attach_preserving_p2mProof_49bedfa52bea
