-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_partitionFatChart
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:41:57.437419+00:00
-- url     : https://prove2.me/submissions/548876f0-4f8e-4129-98c5-c126a3686cc6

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Attach the actual lateral arm sleeves without moving the marked outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

theorem FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap
    {g : ℤ} {A B : HalfOpenLatticeBox 3} {x y : Site 3} (hx : x ∈ A.cells) (hy : y ∈ B.cells)
    (hDisjoint : Disjoint A.cells B.cells) (hStep : WireGridAdjacent x y)
    (levels : Fin 3 → Finset ℤ)
    (hA : ∀ j, A.lower j ∈ levels j ∧ A.upper j ∈ levels j)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hGap : ∀ j l u, l ∈ levels j → u ∈ levels j → l < u → g ≤ u - l) :
    FatRectangularFaceAdjacent g A B := by
  obtain ⟨axis, hNormal, hOther⟩ := hStep
  have hxN := hx axis
  have hyN := hy axis
  have hNoY : ¬ (A.lower axis ≤ y axis ∧ y axis < A.upper axis) := by
    intro h
    apply Set.disjoint_left.mp hDisjoint _ hy
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [← hOther j hj]
      exact hx j
  have hNoX : ¬ (B.lower axis ≤ x axis ∧ x axis < B.upper axis) := by
    intro h
    apply Set.disjoint_left.mp hDisjoint hx
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [hOther j hj]
      exact hy j
  refine ⟨axis, ?_, ?_⟩
  · rcases hNormal with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro j hj
    have hl : max (A.lower j) (B.lower j) ∈ levels j := by
      rw [max_def]
      split
      · exact (hB j).1
      · exact (hA j).1
    have hu : min (A.upper j) (B.upper j) ∈ levels j := by
      rw [min_def]
      split
      · exact (hA j).2
      · exact (hB j).2
    have hxa := hx j
    have hxb := hy j
    rw [← hOther j hj] at hxb
    exact hGap j _ _ hl hu ((max_le hxa.1 hxb.1).trans_lt (lt_min hxa.2 hxb.2))





end ContinuousRectangleTilings

end

/-! A literal rectangular partition with verified joint endpoint gaps
gives a fat chart while retaining every original cell. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_partitionFatChart_p2mProof_28c89133d93d {ι : Type} [Fintype ι] (root : ι)
    (fat : ℕ) (hFat : 0 < fat) (U : Finset (Site 3)) (box : ι → HalfOpenLatticeBox 3)
    (hCover : Finset.univ.biUnion (fun i => (box i).finsetCells) = U)
    (hPair : Pairwise fun i j => Disjoint (box i).finsetCells (box j).finsetCells)
    (hWidth : ∀ i j, (fat : ℤ) ≤ (box i).upper j - (box i).lower j)
    (levels : Fin 3 → Finset ℤ)
    (hCuts : ∀ i j, (box i).lower j ∈ levels j ∧ (box i).upper j ∈ levels j)
    (hGap : ∀ j l u, l ∈ levels j → u ∈ levels j → l < u → (fat : ℤ) ≤ u - l)
    (hConn : RegionPathConnected WireGridAdjacent (U : Set (Site 3))) :
    ∃ A : ExteriorFatChart fat U, A.count = Fintype.card ι ∧
      ∃ e : ι ≃ Fin A.count, ∀ i, A.cell (e i) = box i := by
  classical
  have hPositive (i : ι) (j : Fin 3) : (box i).lower j < (box i).upper j := by
    have hw := hWidth i j
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hLower (i : ι) : (box i).lower ∈ (box i).cells := fun j => ⟨le_rfl, hPositive i j⟩
  have hSub (i : ι) : (box i).finsetCells ⊆ U := by
    rw [← hCover]
    exact Finset.subset_biUnion_of_mem (fun i => (box i).finsetCells) (Finset.mem_univ i)
  have hChoice (u : Site 3) (hu : u ∈ U) : ∃ i, u ∈ (box i).cells := by
    rw [← hCover] at hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact ⟨i, ((box i).mem_finsetCells_iff _).mp hi⟩
  let owner (u : Site 3) : ι := if hu : u ∈ U then Classical.choose (hChoice u hu) else root
  have hOwn (u : Site 3) (hu : u ∈ U) : u ∈ (box (owner u)).cells := by
    simpa only [owner, dif_pos hu] using Classical.choose_spec (hChoice u hu)
  have hOwner (i : ι) : owner (box i).lower = i := by
    have hu := hOwn (box i).lower (hSub i (((box i).mem_finsetCells_iff _).mpr (hLower i)))
    by_contra hne
    exact Finset.disjoint_left.mp (hPair hne)
      (((box (owner (box i).lower)).mem_finsetCells_iff _).mpr hu)
      (((box i).mem_finsetCells_iff _).mpr (hLower i))
  let adj := fun i j => FatRectangularFaceAdjacent fat (box i) (box j)
  have lift {u v : Site 3} (path : RegionPath WireGridAdjacent (U : Set (Site 3)) u v) :
      Relation.ReflTransGen adj (owner u) (owner v) := by
    induction path with
    | refl => exact .refl
    | @tail x y _ hStep ih =>
      by_cases hSame : owner x = owner y
      · exact hSame ▸ ih
      · have hD : Disjoint (box (owner x)).cells (box (owner y)).cells := by
          apply Set.disjoint_left.mpr
          intro p hp hq
          exact Finset.disjoint_left.mp (hPair hSame)
            (((box (owner x)).mem_finsetCells_iff _).mpr hp)
            (((box (owner y)).mem_finsetCells_iff _).mpr hq)
        exact ih.tail (FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap
          (hOwn x hStep.1) (hOwn y hStep.2.1) hD hStep.2.2 levels
          (hCuts (owner x)) (hCuts (owner y)) hGap)
  have hPaths (i : ι) : Relation.ReflTransGen adj root i := by
    have hp := lift (hConn
      (hSub root (((box root).mem_finsetCells_iff _).mpr (hLower root)))
      (hSub i (((box i).mem_finsetCells_iff _).mpr (hLower i))))
    simpa only [hOwner] using hp
  let e := Fintype.equivFin ι
  let cell := fun v : Fin (Fintype.card ι) => box (e.symm v)
  have hCover' : Finset.univ.biUnion (fun v => (cell v).finsetCells) = U := by
    rw [← hCover]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e.symm v, hv⟩,
      fun ⟨i, hi⟩ => ⟨e i, by simpa only [cell, Equiv.symm_apply_apply] using hi⟩⟩
  have hPair' : Pairwise fun i j => Disjoint (cell i).cells (cell j).cells := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp (hPair (fun he => hij (e.symm.injective he)))
      (((cell i).mem_finsetCells_iff _).mpr hp) (((cell j).mem_finsetCells_iff _).mpr hq)
  have hPaths' (v : Fin (Fintype.card ι)) :
      Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent fat (cell i) (cell j)) (e root) v := by
    have hp : Relation.ReflTransGen
        (fun i j => FatRectangularFaceAdjacent fat (cell i) (cell j))
        (e root) (e (e.symm v)) := Relation.ReflTransGen.lift e (fun i j hij => by
      simpa only [cell, Equiv.symm_apply_apply] using hij) (hPaths (e.symm v))
    simpa only [Equiv.apply_symm_apply] using hp
  let A : ExteriorFatChart fat U :=
    ⟨Fintype.card ι, cell, e root, hCover', hPair', fun v => hWidth (e.symm v), hPaths'⟩
  refine ⟨A, rfl, e, ?_⟩
  intro i
  exact congrArg box (e.symm_apply_apply i)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_partitionFatChart_p2mProof_28c89133d93d := @ContinuousRectangleTilings.exists_partitionFatChart_p2mProof_28c89133d93d
