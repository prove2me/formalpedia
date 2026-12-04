-- Prove2me | Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
-- name    : RectangleTilingsCompressedCutFamilies
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:42:46.15172+00:00
-- url     : https://prove2.me/theorems/175dd86c-34a8-5192-9239-93adae35daad
-- title:
--   RectangleTilingsCompressedCutFamilies

import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_fa.hex_b9.Def_RectangleTilingsCutAtlasReadback
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_b0.hex_6c.Def_RectangleTilingsCompressExteriorCharts
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching

/-! Shared cut atlas for finite literal box inventories and their residuals. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

section

variable {levels : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
  (C : ∀ j, FiniteCutCompression (levels j) period keep)

theorem stretch_compressed_cutFamily {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (hCuts : ∀ t ∈ I, UsesCuts levels (B t)) :
    stretchRegion (fun j => (C j).stretch) (I.biUnion fun t => (compressCutBox C (B t)).finsetCells) =
      I.biUnion (fun t => (B t).finsetCells) := by
  rw [stretchRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro t ht
  rw [stretchRegion_box _ (fun j => (C j).mono), stretched_compressCutBox C (B t) (hCuts t ht)]

theorem finiteRegionCharge_compressed_cutFamily_eq {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (hQPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (hCuts : ∀ t ∈ I, UsesCuts levels (B t))
    (hOrd : ∀ i ∈ I, ∀ j, (B i).lower j ≤ (B i).upper j)
    (hPair : (I : Set ι).PairwiseDisjoint (fun t => (B t).finsetCells)) :
    finiteRegionCharge Q (I.biUnion fun t => (compressCutBox C (B t)).finsetCells) =
      finiteRegionCharge Q (I.biUnion fun t => (B t).finsetCells) := by
  have hPair' : (I : Set ι).PairwiseDisjoint (fun t => (compressCutBox C (B t)).finsetCells) := by
    intro s hs t ht hne
    apply (stretchRegion_disjoint_iff (fun j => (C j).stretch) (fun j => (C j).mono) _ _).mp
    rw [stretchRegion_box _ (fun j => (C j).mono), stretchRegion_box _ (fun j => (C j).mono),
      stretched_compressCutBox C _ (hCuts s hs), stretched_compressCutBox C _ (hCuts t ht)]
    exact hPair hs ht hne
  calc
    _ = ∑ t ∈ I, finiteRegionCharge Q (compressCutBox C (B t)).finsetCells := by
      unfold finiteRegionCharge
      exact Finset.sum_biUnion hPair'
    _ = ∑ t ∈ I, finiteRegionCharge Q (B t).finsetCells := by
      exact Finset.sum_congr rfl fun t ht =>
        finiteRegionCharge_compressCutBox_eq C hQ hQPeriod (hCuts t ht) (hOrd t ht)
    _ = _ := by
      unfold finiteRegionCharge
      exact (Finset.sum_biUnion hPair).symm

/-- Preserve the exact charge of a chart after removing its literal
array inventory. Each deleted box retains its own phase and nesting. -/
theorem ExteriorFatChart.charge_compressCuts_sdiff {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (hFat : 0 < fat) (hKeep : fat ≤ keep) (hChartCuts : ∀ v, UsesCuts levels (A.cell v))
    {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (hCuts : ∀ t ∈ I, UsesCuts levels (B t))
    (hOrd : ∀ t ∈ I, ∀ j, (B t).lower j ≤ (B t).upper j)
    (hPair : (I : Set ι).PairwiseDisjoint (fun t => (B t).finsetCells))
    (hInside : (I.biUnion fun t => (B t).finsetCells) ⊆ region) :
    let target := Finset.univ.biUnion fun v => (compressCutBox C (A.cell v)).finsetCells
    let holes := I.biUnion fun t => (compressCutBox C (B t)).finsetCells
    finiteRegionCharge Q (target \ holes) =
      finiteRegionCharge Q (region \ I.biUnion (fun t => (B t).finsetCells)) := by
  intro target holes
  have hs : holes ⊆ target := by
    apply (stretchRegion_subset_iff (fun j => (C j).stretch) (fun j => (C j).mono) _ _).mp
    dsimp only [target, holes]
    rw [stretch_compressed_cutFamily C I B hCuts, A.stretch_compressed_chart C hChartCuts]
    exact hInside
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hs, finiteRegionCharge_sdiff_of_subset _ _ _ hInside]
  exact congrArg₂ (· - ·) (A.charge_compressCuts C hQ hPeriod hFat hKeep hChartCuts)
    (finiteRegionCharge_compressed_cutFamily_eq C hQ hPeriod I B hCuts hOrd hPair)

end

end ContinuousRectangleTilings


