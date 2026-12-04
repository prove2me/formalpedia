-- Prove2me | Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
-- name    : RectangleTilingsFiniteChargeCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:49:31.960509+00:00
-- url     : https://prove2.me/theorems/037b53dc-35b0-50e5-b55c-5933a1e620ea
-- title:
--   RectangleTilingsFiniteChargeCatalogue

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Definitions.hex_83.hex_fa.Def_RectangleTilingsPositiveFaceCharges
import Definitions.hex_a9.hex_8d.Def_RectangleTilingsIncidenceRouting
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_e4.hex_6e.Def_RectangleTilingsArithmetic

/-!
# Finite charge catalogues for projected carriers

In dimension three, a box charge is determined by the anchor and width
residues. A finite collection of charges gives a single finite catalogue
of face-routing weights.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem exists_pos_common_side_multiple {d : ℕ} (P : Finset (Box d)) :
    ∃ M : ℕ, 0 < M ∧ ∀ R ∈ P, ∀ i : Fin d, (R i : ℕ) ∣ M := by
  refine ⟨∏ R ∈ P, volume R, ?_, ?_⟩
  · apply Finset.prod_pos
    intro R _
    apply Finset.prod_pos
    exact fun i _ => (R i).property
  · intro R hR i
    exact (side_dvd_volume R i).trans (Finset.dvd_prod_of_mem volume hR)

noncomputable def boxChargeCatalogueThree (P : Finset (Box 3)) (M : ℕ) :
    Finset (RectangleChargeRing P) := by
  classical
  let phases := (Fin 3 → Fin M) × (Fin 3 → Fin M)
  exact insert 0 ((Finset.univ : Finset phases).image fun r =>
    boxFactorCharge P (fun i => (r.1 i).val) (fun i => (r.2 i).val))

/-- The charge of every literal three-dimensional box belongs to the
same finite catalogue, including when the box is empty. -/
theorem TwoAxisCondition.latticeBoxCharge_mem_catalogue_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (B : HalfOpenLatticeBox 3) :
    finiteRegionCharge P B.finsetCells ∈ boxChargeCatalogueThree P M := by
  classical
  by_cases hordered : ∀ i, B.lower i ≤ B.upper i
  · have hMp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
    let lowerPhase (i : Fin 3) : Fin M := ⟨(B.lower i % (M : ℤ)).toNat, by
      have he := Int.toNat_of_nonneg (Int.emod_nonneg (B.lower i) hMp.ne')
      have hk := Int.emod_lt_of_pos (B.lower i) hMp
      rw [← he] at hk
      exact_mod_cast hk⟩
    let length := latticeBoxSideLengths B
    let widthPhase (i : Fin 3) : Fin M := ⟨length i % M, Nat.mod_lt _ hMpos⟩
    have ha (i : Fin 3) : Int.ModEq (M : ℤ) (B.lower i) ((lowerPhase i).val : ℤ) := by
      have hz := Int.toNat_of_nonneg (Int.emod_nonneg (B.lower i) hMp.ne')
      simpa only [lowerPhase, hz] using (Int.mod_modEq (B.lower i) (M : ℤ)).symm
    have hside (i : Fin 3) : Nat.ModEq M (length i) (widthPhase i).val :=
      (Nat.mod_modEq _ _).symm
    have hmod := hP.boxFactorCharge_eq_of_modEq_three M hM B.lower
      (fun i => ((lowerPhase i).val : ℤ)) length (fun i => (widthPhase i).val) ha hside
    have he := finiteRegionCharge_eq_boxFactorCharge P B.lower length
    rw [runGeometryBox_sideLengths_eq B hordered] at he
    change finiteRegionCharge P B.finsetCells = _ at he
    rw [he, hmod]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(lowerPhase, widthPhase), Finset.mem_univ _, rfl⟩
  · push Not at hordered
    obtain ⟨i, hi⟩ := hordered
    have hempty : B.finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h := (B.mem_finsetCells_iff u).mp hu i
      omega
    rw [hempty]
    simp [finiteRegionCharge, boxChargeCatalogueThree]

/-- Sums of at most `N` entries from a fixed finite alphabet. -/
noncomputable def boundedChargeSumCatalogue {A : Type*} [AddCommMonoid A]
    (W : Finset A) (N : ℕ) : Finset A := by
  classical
  exact (Finset.range (N + 1)).biUnion fun n =>
    (Fintype.piFinset fun _ : Fin n => W).image (fun q => ∑ j, q j)

theorem sum_mem_boundedChargeSumCatalogue {A : Type*} [AddCommMonoid A]
    (W : Finset A) {N n : ℕ} (hn : n ≤ N) (q : Fin n → A) (hq : ∀ j, q j ∈ W) :
    (∑ j, q j) ∈ boundedChargeSumCatalogue W N := by
  classical
  rw [boundedChargeSumCatalogue]
  exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨q, Fintype.mem_piFinset.mpr hq, rfl⟩⟩

theorem TwoAxisCondition.boxUnion_charge_mem_boundedCatalogue_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    {N n : ℕ} (hn : n ≤ N) (boxes : Fin n → HalfOpenLatticeBox 3)
    (hdis : (Set.univ : Set (Fin n)).PairwiseDisjoint (fun j => (boxes j).finsetCells)) :
    finiteRegionCharge P (Finset.univ.biUnion fun j => (boxes j).finsetCells) ∈
      boundedChargeSumCatalogue (boxChargeCatalogueThree P M) N := by
  classical
  have hs : finiteRegionCharge P (Finset.univ.biUnion fun j => (boxes j).finsetCells) =
      ∑ j, finiteRegionCharge P (boxes j).finsetCells := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion (by simpa using hdis)
  rw [hs]
  exact sum_mem_boundedChargeSumCatalogue _ hn _ fun j =>
    hP.latticeBoxCharge_mem_catalogue_three M hMpos hM (boxes j)









end ContinuousRectangleTilings


