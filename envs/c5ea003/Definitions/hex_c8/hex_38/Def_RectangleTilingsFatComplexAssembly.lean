-- Prove2me | Definitions.hex_c8.hex_38.Def_RectangleTilingsFatComplexAssembly
-- name    : RectangleTilingsFatComplexAssembly
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:12:40.586802+00:00
-- url     : https://prove2.me/theorems/c83882cc-dcc4-5fe6-aa61-5610ddf6bbcb
-- title:
--   RectangleTilingsFatComplexAssembly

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
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Literal positive carrier assembly on a finite cell graph. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Choose at most one signed transfer for each unordered adjacency.
There is one finite alphabet for complexes of bounded size. -/
theorem bounded_oriented_routing_finite_catalogue {A : Type*} [AddCommGroup A]
    (N : ℕ) (C : Finset A) :
    ∃ W : Finset A, ∀ {V : Type} [Fintype V] [LinearOrder V],
      Fintype.card V ≤ N → ∀ (adj : V → V → Prop) (root : V),
      Symmetric adj → (∀ v, Relation.ReflTransGen adj root v) →
      ∀ charge : V → A, (∀ v, charge v ∈ C) → (∑ v, charge v) = 0 →
      ∃ f : V → V → A,
        (∀ u v, f u v ≠ 0 → u < v ∧ adj u v) ∧
        (∀ v, (∑ u, f u v) - (∑ u, f v u) = charge v) ∧
        (∀ u v, f u v ∈ W) := by
  classical
  obtain ⟨W, hW⟩ := bounded_graph_routing_finite_catalogue N C
  refine ⟨insert 0 ((W ×ˢ W).image fun p => p.1 - p.2), ?_⟩
  intro V _ _ hN adj root symm conn charge hc hzero
  obtain ⟨f, hf, hb, hm⟩ := hW hN adj root conn charge hc hzero
  let g (u v : V) := if u < v then f u v - f v u else 0
  have hdiff (u v : V) : g u v - g v u = f u v - f v u := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · simp [g, huv, not_lt_of_gt huv]
    · simp [g]
    · simp only [g, if_neg (not_lt_of_gt hvu), if_pos hvu, zero_sub, neg_sub]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro u v h
    have hlt : u < v := by
      by_contra hn
      exact h (if_neg hn)
    refine ⟨hlt, ?_⟩
    by_contra hn
    have h₁ : f u v = 0 := not_not.mp fun hne => hn (hf u v hne)
    have h₂ : f v u = 0 := not_not.mp fun hne => hn (symm (hf v u hne))
    exact h (by simp [g, h₁, h₂])
  · intro v
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff]
    rw [Finset.sum_sub_distrib]
    exact hb v
  · intro u v
    by_cases huv : u < v
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(f u v, f v u), Finset.mem_product.mpr ⟨hm u v, hm v u⟩,
        (if_pos huv).symm⟩
    · change (if u < v then f u v - f v u else 0) ∈ _
      rw [if_neg huv]
      exact Finset.mem_insert_self _ _

/-- The charge alphabet for a box with a bounded number of disjoint
rectangular holes. The positions and side lengths may be arbitrary. -/
noncomputable def puncturedBoxChargeCatalogueThree (P : Finset (Box 3)) (M N : ℕ) :
    Finset (RectangleChargeRing P) := by
  classical
  let boxes := boxChargeCatalogueThree P M
  exact (boxes ×ˢ boundedChargeSumCatalogue boxes N).image fun p => p.1 - p.2

theorem TwoAxisCondition.puncturedBox_charge_mem_catalogue_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    {N n : ℕ} (hn : n ≤ N) (B : HalfOpenLatticeBox 3) (H : Fin n → HalfOpenLatticeBox 3)
    (hdis : (Set.univ : Set (Fin n)).PairwiseDisjoint (fun j => (H j).finsetCells))
    (hsub : ∀ j, (H j).finsetCells ⊆ B.finsetCells) :
    finiteRegionCharge P (B.finsetCells \ (Finset.univ.biUnion fun j => (H j).finsetCells)) ∈
      puncturedBoxChargeCatalogueThree P M N := by
  classical
  let U := Finset.univ.biUnion fun j => (H j).finsetCells
  have hU : U ⊆ B.finsetCells := by
    intro u hu
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hu
    exact hsub j hj
  have he := finiteRegionCharge_union P (B.finsetCells \ U) U Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hU] at he
  apply Finset.mem_image.mpr
  refine ⟨(finiteRegionCharge P B.finsetCells, finiteRegionCharge P U), Finset.mem_product.mpr
    ⟨hP.latticeBoxCharge_mem_catalogue_three M hMpos hM B,
      hP.boxUnion_charge_mem_boundedCatalogue_three M hMpos hM hn H hdis⟩, ?_⟩
  exact (eq_sub_iff_add_eq.mpr he.symm).symm

private theorem complexCharge_biUnion {d : ℕ} {ι : Type*} (P : Finset (Box d)) (I : Finset ι)
    (U : ι → Finset (Site d)) (h : (I : Set ι).PairwiseDisjoint U) :
    finiteRegionCharge P (I.biUnion U) = ∑ i ∈ I, finiteRegionCharge P (U i) := by
  unfold finiteRegionCharge
  exact Finset.sum_biUnion h

private theorem complexCharge_inter_biUnion {V : Type*} [Fintype V]
    {P : Finset (Box 3)} (cell : Finset (Site 3)) (carrier : V × V → Finset (Site 3))
    (hdis : Pairwise fun e e' => Disjoint (carrier e) (carrier e')) :
    finiteRegionCharge P (cell ∩ Finset.univ.biUnion carrier) =
      ∑ e, finiteRegionCharge P (cell ∩ carrier e) := by
  classical
  have he : cell ∩ Finset.univ.biUnion carrier =
      Finset.univ.biUnion (fun e => cell ∩ carrier e) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hv, e, he⟩ => ⟨e, hv, he⟩, fun ⟨e, hv, he⟩ => ⟨hv, e, he⟩⟩
  rw [he]
  exact complexCharge_biUnion P _ _ (fun e _ e' _ he =>
    (hdis he).mono Finset.inter_subset_right Finset.inter_subset_right)

private theorem compatibleTransfer_remainder_neutral {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finset (Box 3)} (cell : V → Finset (Site 3)) (f : V → V → RectangleChargeRing P)
    (hbal : ∀ v, (∑ u, f u v) - (∑ u, f v u) = finiteRegionCharge P (cell v))
    (carrier : V × V → Finset (Site 3))
    (hdis : Pairwise fun e e' => Disjoint (carrier e) (carrier e'))
    (hfragment : ∀ e v, finiteRegionCharge P (cell v ∩ carrier e) =
      (if v = e.2 then f e.1 e.2 else 0) - (if v = e.1 then f e.1 e.2 else 0))
    (v : V) : finiteRegionCharge P (cell v \ Finset.univ.biUnion carrier) = 0 := by
  let used := Finset.univ.biUnion carrier
  have hsum : finiteRegionCharge P (cell v ∩ used) = finiteRegionCharge P (cell v) := by
    rw [complexCharge_inter_biUnion (cell v) carrier hdis]
    simp only [hfragment, Finset.sum_sub_distrib]
    rw [← hbal v]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp
    · rw [Fintype.sum_prod_type]
      simp
  have hd : Disjoint (cell v \ used) (cell v ∩ used) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2
  have hu : (cell v \ used) ∪ (cell v ∩ used) = cell v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hc := finiteRegionCharge_union P _ _ hd
  rw [hu, hsum] at hc
  apply add_right_cancel (b := finiteRegionCharge P (cell v))
  simpa only [zero_add] using hc.symm

/-- Transfer carriers and the neutral remainder of every cell give an exact
positive partition of the previously punctured complex. -/
theorem fatComplex_assemble_of_literal_transfers {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finset (Box 3)} (cell : V → Finset (Site 3))
    (hcell : Pairwise fun v w => Disjoint (cell v) (cell w))
    (f : V → V → RectangleChargeRing P)
    (hbal : ∀ v, (∑ u, f u v) - (∑ u, f v u) = finiteRegionCharge P (cell v))
    (carrier : V × V → Finset (Site 3))
    (hdis : Pairwise fun e e' => Disjoint (carrier e) (carrier e'))
    (hinc : ∀ e, carrier e ⊆ cell e.1 ∪ cell e.2)
    (htile : ∀ e, FiniteRegionTiling P (carrier e))
    (hfragment : ∀ e v, finiteRegionCharge P (cell v ∩ carrier e) =
      (if v = e.2 then f e.1 e.2 else 0) - (if v = e.1 then f e.1 e.2 else 0))
    (hfill : ∀ v, finiteRegionCharge P (cell v \ (Finset.univ.biUnion carrier)) = 0 →
      FiniteRegionTiling P (cell v \ (Finset.univ.biUnion carrier))) :
    FiniteRegionTiling P (Finset.univ.biUnion cell) := by
  classical
  let used := Finset.univ.biUnion carrier
  let rest (v : V) := cell v \ used
  have hused : used ⊆ Finset.univ.biUnion cell := by
    intro u hu
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp (hinc e he) with hu | hu
    · exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_univ _, hu⟩
    · exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_univ _, hu⟩
  have hrestDis : Pairwise fun v w => Disjoint (rest v) (rest w) := by
    intro v w hvw
    exact (hcell hvw).mono Finset.sdiff_subset Finset.sdiff_subset
  have hoverlay : Disjoint (Finset.univ.biUnion rest) used := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_sdiff.mp hv).2 hu'
  have hcover : (Finset.univ.biUnion rest) ∪ used = Finset.univ.biUnion cell := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, (Finset.mem_sdiff.mp hv).1⟩
      · exact hused hu
    · intro hu
      by_cases hu' : u ∈ used
      · exact Finset.mem_union_right _ hu'
      · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨v, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hv, hu'⟩⟩)
  have hretile : FiniteRegionTiling P (Finset.univ.biUnion rest) :=
    FiniteRegionTiling.biUnion _ _ (fun _ _ _ _ h => hrestDis h)
      (fun v _ => hfill v (compatibleTransfer_remainder_neutral cell f hbal carrier hdis hfragment v))
  have hcarriers : FiniteRegionTiling P used :=
    FiniteRegionTiling.biUnion _ _ (fun _ _ _ _ h => hdis h) (fun e _ => htile e)
  exact hcover ▸ hretile.union hcarriers hoverlay

end ContinuousRectangleTilings


