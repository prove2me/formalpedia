-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_foreignAnnularChart_with_cells
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:01:12.405381+00:00
-- url     : https://prove2.me/submissions/35d40c2e-d549-493e-92d8-216cefcba35c

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A checked constant-size chart at the raw faces of a foreign rod. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

theorem annularGridCell_fat {d : ℕ} (outer inner : HalfOpenLatticeBox d) (fat : ℤ)
    (hInner : ∀ j, fat ≤ inner.upper j - inner.lower j)
    (hLower : ∀ j, inner.lower j - outer.lower j = 0 ∨ fat ≤ inner.lower j - outer.lower j)
    (hUpper : ∀ j, outer.upper j - inner.upper j = 0 ∨ fat ≤ outer.upper j - inner.upper j)
    (c : Fin d → Option Bool) (hc : AnnularGridValid outer inner c) :
    ∀ j, fat ≤ (annularGridCell outer inner c).upper j - (annularGridCell outer inner c).lower j := by
  intro j
  have hp := hc.1 j
  cases h : c j with
  | none => simpa only [annularGridCell, h, annularGridInterval] using hInner j
  | some side =>
    cases side
    · change (annularGridInterval outer inner j (c j)).1 < (annularGridInterval outer inner j (c j)).2 at hp
      rw [h] at hp
      change outer.lower j < inner.lower j at hp
      change fat ≤ (annularGridInterval outer inner j (c j)).2 - (annularGridInterval outer inner j (c j)).1
      rw [h]
      rcases hLower j with h0 | hf
      · change fat ≤ inner.lower j - outer.lower j
        omega
      · exact hf
    · change (annularGridInterval outer inner j (c j)).1 < (annularGridInterval outer inner j (c j)).2 at hp
      rw [h] at hp
      change inner.upper j < outer.upper j at hp
      change fat ≤ (annularGridInterval outer inner j (c j)).2 - (annularGridInterval outer inner j (c j)).1
      rw [h]
      rcases hUpper j with h0 | hf
      · change fat ≤ outer.upper j - inner.upper j
        omega
      · exact hf

/-- Raw foreign faces remain literal. Only the surrounding enclosure
endpoints belong to the coarse cut list. This local chart has at most
27 cells, independently of every rod length and of the carrier count. -/
theorem exists_foreignAnnularChart_with_cells_p2mProof_57a865836220 (outer inner : HalfOpenLatticeBox 3) (fat : ℤ)
    (hFat : 0 < fat) (hNest : inner.IsNestedIn outer)
    (hInner : ∀ j, fat ≤ inner.upper j - inner.lower j)
    (hLower : ∀ j, inner.lower j - outer.lower j = 0 ∨ fat ≤ inner.lower j - outer.lower j)
    (hUpper : ∀ j, outer.upper j - inner.upper j = 0 ∨ fat ≤ outer.upper j - inner.upper j)
    (hNonspan : ProjectedRodExterior.NonspanningTwo outer inner) :
    ∃ A : ExteriorFatChart fat (outer.finsetCells \ inner.finsetCells), A.count ≤ 27 ∧
      ∀ c, AnnularGridValid outer inner c → ∃ v, A.cell v = annularGridCell outer inner c := by
  classical
  have hPos (j : Fin 3) : inner.lower j < inner.upper j := by have hh := hInner j; omega
  obtain ⟨j, k, hjk, hJ, hK⟩ := hNonspan
  have side (i : Fin 3) (hi : outer.lower i < inner.lower i ∨ inner.upper i < outer.upper i) :
      ∃ b : Bool, (annularGridInterval outer inner i (some b)).1 <
        (annularGridInterval outer inner i (some b)).2 := by
    rcases hi with hi | hi
    · exact ⟨false, hi⟩
    · exact ⟨true, hi⟩
  obtain ⟨sj, hsJ⟩ := side j hJ
  obtain ⟨sk, hsK⟩ := side k hK
  let rootChoice := Function.update (fun _ : Fin 3 => (none : Option Bool)) j (some sj)
  have hRoot : AnnularGridValid outer inner rootChoice := by
    refine ⟨fun i => ?_, ⟨j, by simp [rootChoice]⟩⟩
    by_cases hi : i = j
    · subst i
      simpa only [annularGridCell, rootChoice, Function.update_self] using hsJ
    · simpa only [annularGridCell, rootChoice, Function.update_of_ne hi, annularGridInterval] using hPos i
  let V := ↥(annularGridChoices outer inner)
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let cell (v : Fin (Fintype.card V)) := annularGridCell outer inner (e v).val
  let root : V := ⟨rootChoice, (mem_annularGridChoices outer inner rootChoice).mpr hRoot⟩
  let own (c : Fin 3 → Option Bool) := if hc : c ∈ annularGridChoices outer inner then e.symm ⟨c, hc⟩ else e.symm root
  have hOwn (c : Fin 3 → Option Bool) (hc : c ∈ annularGridChoices outer inner) :
      cell (own c) = annularGridCell outer inner c := by simp only [own, dif_pos hc, cell, Equiv.apply_symm_apply]
  have hWide (v : Fin (Fintype.card V)) := annularGridCell_fat outer inner fat hInner hLower hUpper
    (e v).val ((mem_annularGridChoices outer inner _).mp (e v).property)
  have hMap (c d : Fin 3 → Option Bool) (h : AnnularGridAdjacent outer inner c d) :
      FatRectangularFaceAdjacent fat (cell (own c)) (cell (own d)) := by
    have hc := (mem_annularGridChoices outer inner c).mpr h.1
    have hd := (mem_annularGridChoices outer inner d).mpr h.2.1
    rw [hOwn c hc, hOwn d hd]
    obtain ⟨axis, hFace, hTrans⟩ := annularGridAdjacent_share_face h
    refine ⟨axis, hFace, fun t ht => ?_⟩
    obtain ⟨hl, hu⟩ := hTrans t ht
    rw [← hl, ← hu, min_self, max_self]
    exact annularGridCell_fat outer inner fat hInner hLower hUpper c h.1 t
  refine ⟨⟨Fintype.card V, cell, e.symm root, ?_, ?_, hWide, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← annularGridCells_cover hNest]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨(e v).val, (e v).property, hv⟩
    · rintro ⟨c, hc, hu⟩
      exact ⟨e.symm ⟨c, hc⟩, by simpa only [cell, Equiv.apply_symm_apply] using hu⟩
  · intro v w hvw
    apply Set.disjoint_left.mpr
    intro u hu hv
    have hDisj := annularGridCells_pairwiseDisjoint hNest (e v).property (e w).property
      (fun he => hvw (e.injective (Subtype.ext he)))
    exact Finset.disjoint_left.mp hDisj
      (((cell v).mem_finsetCells_iff _).mpr hu) (((cell w).mem_finsetCells_iff _).mpr hv)
  · intro v
    have hp := annularGrid_connected hPos j k hjk sj sk hsJ hsK rootChoice (e v).val hRoot
      ((mem_annularGridChoices outer inner _).mp (e v).property)
    have hlift : Relation.ReflTransGen (fun u v : Fin (Fintype.card V) =>
        FatRectangularFaceAdjacent fat (cell u) (cell v)) (own rootChoice) (own (e v).val) :=
      Relation.ReflTransGen.lift own hMap hp
    simpa only [own, root, dif_pos ((mem_annularGridChoices outer inner rootChoice).mpr hRoot),
      dif_pos (e v).property, Subtype.coe_eta, Equiv.symm_apply_apply] using hlift
  · simpa only [V, Fintype.card_coe] using annularGridChoices_card_le outer inner
  · exact fun c hc => ⟨own c, hOwn c ((mem_annularGridChoices outer inner c).mpr hc)⟩



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_foreignAnnularChart_with_cells_p2mProof_57a865836220 := @ContinuousRectangleTilings.exists_foreignAnnularChart_with_cells_p2mProof_57a865836220
