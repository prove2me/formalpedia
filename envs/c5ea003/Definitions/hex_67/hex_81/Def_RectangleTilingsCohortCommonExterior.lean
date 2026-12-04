-- Prove2me | Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
-- name    : RectangleTilingsCohortCommonExterior
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:51:48.26758+00:00
-- url     : https://prove2.me/theorems/678182a6-a00e-5e71-8603-0ffa6745b91b
-- title:
--   RectangleTilingsCohortCommonExterior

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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The exact common exterior of literal boxes with a fat endpoint grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open HalfOpenLatticeBox

variable {ι : Type*}

/-- Each collar contains the exposed neighbours of one node and stays out
of the reserved nodes. This remains true after removing any other nodes. -/
theorem regionPathConnected_remove_nodes_with_collars {A κ : Type*} {adj : A → A → Prop}
    (hsymm : Symmetric adj) {ambient : Set A} (S : Finset κ)
    (node collar : κ → Set A) (hamb : RegionPathConnected adj ambient)
    (hPath : ∀ t ∈ S, RegionPathConnected adj (collar t))
    (hNE : ∀ t ∈ S, (collar t).Nonempty)
    (hSafe : ∀ t ∈ S, collar t ⊆ ambient \ {u | ∃ s ∈ S, u ∈ node s})
    (hFront : ∀ t ∈ S, ∀ ⦃u v⦄, u ∈ ambient \ node t → v ∈ ambient →
      v ∈ node t → adj u v → u ∈ collar t) :
    RegionPathConnected adj (ambient \ {u | ∃ t ∈ S, u ∈ node t}) := by
  classical
  have pass (J : Finset κ) (hJS : J ⊆ S) :
      RegionPathConnected adj (ambient \ {u | ∃ t ∈ J, u ∈ node t}) := by
    induction J using Finset.induction_on with
    | empty => simpa using hamb
    | @insert t J ht ih =>
      have hS : t ∈ S := hJS (Finset.mem_insert_self t J)
      have hJ : J ⊆ S := fun _ hu => hJS (Finset.mem_insert_of_mem hu)
      have hEq : ambient \ {u | ∃ t' ∈ insert t J, u ∈ node t'} =
          (ambient \ {u | ∃ t' ∈ J, u ∈ node t'}) \ node t := by
        ext u
        simp only [Set.mem_diff, Set.mem_setOf_eq, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hn⟩
          exact ⟨⟨ha, fun ⟨s, hs, hu⟩ => hn ⟨s, Or.inr hs, hu⟩⟩,
            fun hu => hn ⟨t, Or.inl rfl, hu⟩⟩
        · rintro ⟨⟨ha, hn⟩, h⟩
          refine ⟨ha, ?_⟩
          rintro ⟨s, rfl | hs, hu⟩
          · exact h hu
          · exact hn ⟨s, hs, hu⟩
      rw [hEq]
      apply regionPathConnected_sdiff_of_collar hsymm (ih hJ) (hPath t hS) (hNE t hS)
      · intro u hu
        obtain ⟨ha, hs⟩ := hSafe t hS hu
        exact ⟨⟨ha, fun ⟨s, h, hu'⟩ => hs ⟨s, hJ h, hu'⟩⟩, fun hu' => hs ⟨t, hS, hu'⟩⟩
      · intro u v hu hv hn huv
        exact hFront t hS ⟨hu.1.1, hu.2⟩ hv.1 hn huv
  exact pass S (Finset.Subset.refl _)



private theorem eq_gridInterval_of_common_value {A B : HalfOpenLatticeBox 3}
    {levels : Fin 3 → Finset ℤ} (hA : A.IsGridCell levels) (hB : B.IsGridCell levels)
    (j : Fin 3) (x : ℤ) (hx : A.lower j ≤ x ∧ x < A.upper j)
    (hy : B.lower j ≤ x ∧ x < B.upper j) :
    A.lower j = B.lower j ∧ A.upper j = B.upper j := by
  have hlo := hA.level_outside (hB j).1
  have hlo' := hB.level_outside (hA j).1
  have hhi := hA.level_outside (hB j).2.1
  have hhi' := hB.level_outside (hA j).2.1
  omega

private theorem gridCells_faceContact_of_step {A B : HalfOpenLatticeBox 3}
    {levels : Fin 3 → Finset ℤ} {fat : ℤ} (hA : A.IsGridCell levels) (hB : B.IsGridCell levels)
    (hFat : ∀ j, fat ≤ A.upper j - A.lower j)
    {x y : Site 3} (hx : x ∈ A.cells) (hy : y ∈ B.cells) (hne : A ≠ B)
    (hxy : WireGridAdjacent x y) : FatRectangularFaceAdjacent fat A B := by
  obtain ⟨axis, step, ht⟩ := hxy
  have ht' (j : Fin 3) (hj : j ≠ axis) : A.lower j = B.lower j ∧ A.upper j = B.upper j :=
    eq_gridInterval_of_common_value hA hB j (x j) (hx j) (by rw [ht j hj]; exact hy j)
  have hAway (h : B.lower axis ≤ x axis ∧ x axis < B.upper axis) : False := by
    apply hne (hA.eq_of_common_site hB hx ?_)
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [ht j hj]
      exact hy j
  have hAway' (h : A.lower axis ≤ y axis ∧ y axis < A.upper axis) : False := by
    apply hne (hA.eq_of_common_site hB ?_ hy)
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [← ht j hj]
      exact hx j
  refine ⟨axis, ?_, fun j hj => ?_⟩
  · have hx' := hx axis
    have hy' := hy axis
    rcases step with step | step
    · have hA' : A.upper axis = y axis := by
        by_contra hn
        apply hAway'
        omega
      have hB' := hB.level_outside (hA axis).2.1
      exact Or.inl (by omega)
    · have hB' : B.upper axis = x axis := by
        by_contra hn
        apply hAway
        omega
      have hA' := hA.level_outside (hB axis).2.1
      exact Or.inr (by omega)
  · obtain ⟨hl, hu⟩ := ht' j hj
    rw [← hl, ← hu, min_self, max_self]
    exact hFat j

def cohortCommonExterior (ambient : HalfOpenLatticeBox 3) (S : Finset ι)
    (obstacle : ι → HalfOpenLatticeBox 3) : Finset (Site 3) :=
  ambient.finsetCells \ S.biUnion (fun j => (obstacle j).finsetCells)

private def exteriorGridBoxes (levels : Fin 3 → Finset ℤ) (ambient : HalfOpenLatticeBox 3)
    (S : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3) : Finset (HalfOpenLatticeBox 3) := by
  classical
  exact (latticeGridBoxes levels).filter (fun C => C.lower ∈ cohortCommonExterior ambient S obstacle)

private theorem exterior_grid_partition (levels : Fin 3 → Finset ℤ) (ambient : HalfOpenLatticeBox 3)
    (S : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (hAmbient : ∀ j, ambient.lower j ∈ levels j ∧ ambient.upper j ∈ levels j)
    (hObs : ∀ t ∈ S, ∀ j, (obstacle t).lower j ∈ levels j ∧ (obstacle t).upper j ∈ levels j) :
    let F := exteriorGridBoxes levels ambient S obstacle
    (∀ C ∈ F, C.finsetCells ⊆ cohortCommonExterior ambient S obstacle) ∧
    (∀ u ∈ cohortCommonExterior ambient S obstacle, ∃ C ∈ F, u ∈ C.cells) := by
  classical
  dsimp only
  have combo {C : HalfOpenLatticeBox 3} (hc : C.IsGridCell levels)
      {u v : Site 3} (hu : u ∈ C.cells) (hv : v ∈ C.cells) :
      u ∈ cohortCommonExterior ambient S obstacle ↔ v ∈ cohortCommonExterior ambient S obstacle := by
    have hEq (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j) :
        u ∈ B.finsetCells ↔ v ∈ B.finsetCells := by
      rw [B.mem_finsetCells_iff, B.mem_finsetCells_iff]
      exact hc.mem_box_iff hB hu hv
    simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_biUnion, hEq ambient hAmbient]
    exact and_congr_right fun _ => not_congr (exists_congr fun t =>
      and_congr_right fun ht => hEq (obstacle t) (hObs t ht))
  constructor
  · intro C hC u hu
    have h := Finset.mem_filter.mp hC
    have hc := mem_latticeGridBoxes.mp h.1
    exact (combo hc (fun j => ⟨le_rfl, (hc j).2.2.1⟩) ((C.mem_finsetCells_iff u).mp hu)).mp h.2
  · intro u hu
    have hA := (ambient.mem_finsetCells_iff u).mp (Finset.mem_sdiff.mp hu).1
    obtain ⟨C, hc, huC⟩ := HalfOpenLatticeBox.exists_gridCell_containing levels u
      (fun j => ⟨ambient.lower j, (hAmbient j).1, (hA j).1⟩)
      (fun j => ⟨ambient.upper j, (hAmbient j).2, (hA j).2⟩)
    exact ⟨C, Finset.mem_filter.mpr ⟨mem_latticeGridBoxes.mpr hc,
      (combo hc huC (fun j => ⟨le_rfl, (hc j).2.2.1⟩)).mp hu⟩, huC⟩

/-- Turn any genuine site-level exterior connectivity proof into connected
fat face windows for the exact common grid partition. The cell count
depends on endpoint count, with no bound on the distances between cuts. -/
theorem exists_fatCohortCommonExterior_grid_with_grid (levels : Fin 3 → Finset ℤ)
    (ambient : HalfOpenLatticeBox 3) (S : Finset ι) (obstacle : ι → HalfOpenLatticeBox 3)
    (N fat : ℕ) (hN : ∀ j, (levels j).card ≤ N)
    (hAmbient : ∀ j, ambient.lower j ∈ levels j ∧ ambient.upper j ∈ levels j)
    (hObs : ∀ t ∈ S, ∀ j, (obstacle t).lower j ∈ levels j ∧ (obstacle t).upper j ∈ levels j)
    (hGap : ∀ j a b, a ∈ levels j → b ∈ levels j → a < b → (fat : ℤ) ≤ b - a)
    (hConn : RegionPathConnected WireGridAdjacent (cohortCommonExterior ambient S obstacle : Set (Site 3)))
    (hNE : (cohortCommonExterior ambient S obstacle).Nonempty) :
    ∃ (m : ℕ) (cell : Fin m → HalfOpenLatticeBox 3) (root : Fin m),
      m ≤ (N * N) ^ 3 ∧
      (Finset.univ.biUnion fun v => (cell v).finsetCells) = cohortCommonExterior ambient S obstacle ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      (∀ v, (cell v).IsGridCell levels) ∧
      (∀ v, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v)) root v) := by
  classical
  let U := cohortCommonExterior ambient S obstacle
  let F := exteriorGridBoxes levels ambient S obstacle
  have hC (C : ↥F) : C.val.IsGridCell levels :=
    mem_latticeGridBoxes.mp (Finset.mem_filter.mp C.property).1
  have hFat (C : ↥F) (j : Fin 3) : (fat : ℤ) ≤ C.val.upper j - C.val.lower j :=
    hGap j _ _ (hC C j).1 (hC C j).2.1 (hC C j).2.2.1
  have hLower (C : ↥F) : C.val.lower ∈ C.val.cells :=
    fun j => ⟨le_rfl, (hC C j).2.2.1⟩
  obtain ⟨hSub, hCover⟩ := exterior_grid_partition levels ambient S obstacle hAmbient hObs
  obtain ⟨u₀, hu₀⟩ := hNE
  obtain ⟨C₀, hC₀, _⟩ := hCover u₀ hu₀
  let root : ↥F := ⟨C₀, hC₀⟩
  have hChoice (u : Site 3) (hu : u ∈ U) : ∃ C : ↥F, u ∈ C.val.cells := by
    obtain ⟨C, hC', hu⟩ := hCover u hu
    exact ⟨⟨C, hC'⟩, hu⟩
  let owner (u : Site 3) : ↥F := if hu : u ∈ U then Classical.choose (hChoice u hu) else root
  have hOwn (u : Site 3) (hu : u ∈ U) : u ∈ (owner u).val.cells := by
    simpa only [owner, dif_pos hu] using Classical.choose_spec (hChoice u hu)
  have hOwner (C : ↥F) : owner C.val.lower = C := by
    have h := hSub C.val C.property ((C.val.mem_finsetCells_iff _).mpr (hLower C))
    exact Subtype.ext ((hC (owner C.val.lower)).eq_of_common_site (hC C) (hOwn _ h) (hLower C))
  let adj (C D : ↥F) := FatRectangularFaceAdjacent fat C.val D.val
  have lift {x y : Site 3} (p : RegionPath WireGridAdjacent (U : Set (Site 3)) x y) :
      Relation.ReflTransGen adj (owner x) (owner y) := by
    induction p with
    | refl => exact .refl
    | @tail x y _ hp ih =>
      have hx := hOwn x hp.1
      have hy := hOwn y hp.2.1
      by_cases he : owner x = owner y
      · exact he ▸ ih
      · exact ih.tail (gridCells_faceContact_of_step (hC (owner x)) (hC (owner y))
          (hFat (owner x)) hx hy (fun hv => he (Subtype.ext hv)) hp.2.2)
  have hPath (C : ↥F) : Relation.ReflTransGen adj root C := by
    have h := lift (hConn (hSub root.val root.property ((root.val.mem_finsetCells_iff _).mpr (hLower root)))
      (hSub C.val C.property ((C.val.mem_finsetCells_iff _).mpr (hLower C))))
    simpa only [hOwner root, hOwner C] using h
  let e := (Fintype.equivFin ↥F).symm
  let cell (v : Fin (Fintype.card ↥F)) := (e v).val
  have hCount : F.card ≤ (N * N) ^ 3 :=
    (Finset.card_filter_le _ _).trans (latticeGridBoxes_card_le levels N hN)
  refine ⟨Fintype.card ↥F, cell, e.symm root, by simpa only [Fintype.card_coe] using hCount,
    ?_, ?_, fun v => hFat (e v), fun v => hC (e v), ?_⟩
  · ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv⟩
      exact hSub _ (e v).property hv
    · intro hu
      obtain ⟨C, hC', hu'⟩ := hCover u hu
      refine ⟨e.symm ⟨C, hC'⟩, ?_⟩
      simpa only [cell, Equiv.apply_symm_apply] using (C.mem_finsetCells_iff _).mpr hu'
  · intro v w hne
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact hne (e.injective (Subtype.ext ((hC _).eq_of_common_site (hC _) hu hv)))
  · intro v
    have hn : Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v))
        (e.symm root) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun u v huv => by
        simpa only [cell, Equiv.apply_symm_apply] using huv) (hPath (e v))
    simpa only [Equiv.symm_apply_apply] using hn







end ContinuousRectangleTilings


