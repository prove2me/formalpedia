-- Prove2me | Definitions.hex_b7.hex_b1.Def_RectangleTilingsSpacedEnclosureCapCore
-- name    : RectangleTilingsSpacedEnclosureCapCore
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:57:17.503695+00:00
-- url     : https://prove2.me/theorems/b7b1db4e-676b-5b7c-9d87-65b4ee1d535a
-- title:
--   RectangleTilingsSpacedEnclosureCapCore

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_3a.hex_98.Def_RectangleTilingsRetainedEnclosureAtlas
import Definitions.hex_02.hex_ea.Def_RectangleTilingsWideCapCoreCover
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! The actual spaced enclosure endpoints give an exact wide core cover
whose primitive count can be selected before transverse enlargement. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ProjectedRodExterior
open scoped Classical

theorem SpacedPeriodicEnclosureRoster.exists_fatCoreChart
    {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
    {fixed : Fin 3 → Finset ℤ} {M margin spacing budget : ℕ}
    (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)
    (hFaces : ∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j)
    (hB : ∀ j, B.lower j < B.upper j)
    (hPos : ∀ p ∈ I, ∀ j, (X p).lower j < (X p).upper j)
    (hSpan : ∀ p ∈ I, NonspanningTwo B (R.outer p))
    (hPair : (I : Set ι).Pairwise fun p q => (R.outer p).SeparatedBy (R.outer q) 1)
    (fat : ℕ) (hFat : fat ≤ spacing) :
    ∃ A : ExteriorFatChart fat (cohortCommonExterior B I R.outer),
      A.count ≤ (budget * budget) ^ 3 ∧ ∀ p, UsesCuts R.levels (A.cell p) := by
  have hBroad (p : ι) (hp : p ∈ I) (j : Fin 3) : (R.outer p).lower j < (R.outer p).upper j :=
    ((R.enclosed p hp).1 j).1.trans_lt ((hPos p hp j).trans_le ((R.enclosed p hp).1 j).2.2)
  have hN (p : ι) (hp : p ∈ I) := (R.enclosed p hp).2
  have hNonempty : (cohortCommonExterior B I R.outer).Nonempty := by
    by_cases empty : I = ∅
    · refine ⟨B.lower, ?_⟩
      simpa only [cohortCommonExterior, empty, Finset.biUnion_empty, Finset.sdiff_empty] using
        (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hB j⟩)
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨j, _, _, hSide, _⟩ := hSpan p hp
      rcases hSide with hLower | hUpper
      · exact ⟨_, enclosureFaceNeighborSite_mem_exterior B I R.outer p hp (R.outer p) rfl j true
          (hN p hp) (hBroad p hp) hLower (fun q hq hn => hPair hp hq hn.symm)⟩
      · exact ⟨_, enclosureFaceNeighborSite_mem_exterior B I R.outer p hp (R.outer p) rfl j false
          (hN p hp) (hBroad p hp) hUpper (fun q hq hn => hPair hp hq hn.symm)⟩
  obtain ⟨n, cell, root, hCount, hCover, hDisj, hWidth, hGrid, hPath⟩ :=
    exists_fatCohortCommonExterior_grid_with_grid R.levels B I R.outer budget fat R.level_count
      (fun j => ⟨R.keep_fixed j (hFaces j).1, R.keep_fixed j (hFaces j).2⟩) R.endpoints
      (fun j x y hx hy hxy => (Int.ofNat_le.mpr hFat).trans (R.spaced j x hx y hy hxy))
      (connected_exterior I B R.outer hN hBroad hSpan hPair) hNonempty
  exact ⟨⟨n, cell, root, hCover, hDisj, hWidth, hPath⟩, hCount, fun p j => ⟨(hGrid p j).1, (hGrid p j).2.1⟩⟩

theorem exists_uniform_wideCapCoreFromEnclosureRoster_with_cut_gaps (M : ℕ+) (budget : ℕ) :
    ∃ fat limit : ℕ, 0 < fat ∧
    ∀ {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
      {fixed : Fin 3 → Finset ℤ} {margin spacing : ℕ},
    ∀ (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)
      (late : ℕ) (stride : ℤ),
    1 ≤ stride → (late : ℤ) ≤ stride → (M : ℤ) ∣ stride - 1 →
    stride * ((fat : ℤ) + (M : ℤ)) ≤ (spacing : ℤ) →
    (∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j) →
    (∀ j, B.lower j < B.upper j) →
    (∀ p ∈ I, ∀ j, (X p).lower j < (X p).upper j) →
    (∀ p ∈ I, NonspanningTwo B (R.outer p)) →
    (I : Set ι).Pairwise (fun p q => (R.outer p).SeparatedBy (R.outer q) 1) →
    finiteRegionCharge (periodPalette M) (cohortCommonExterior B I R.outer) = 0 →
    ∃ H : AuxiliaryBasePrimitiveCover M late limit (cohortCommonExterior B I R.outer),
      (∀ p j, (late : ℤ) ≤ (H.box p).upper j - (H.box p).lower j) ∧
      ∀ p j x, x ∈ R.levels j →
        ((H.box p).lower j = x ∨ (late : ℤ) ≤ |(H.box p).lower j - x|) ∧
        ((H.box p).upper j = x ∨ (late : ℤ) ≤ |(H.box p).upper j - x|) := by
  obtain ⟨fat, limit, hFat, build⟩ := exists_uniform_wideCapCoreCover_with_cut_gaps M ((budget * budget) ^ 3) budget
  refine ⟨fat, limit, hFat, ?_⟩
  intro ι I B X fixed margin spacing R late stride hStride hLate hM hSpace hFaces hB hPos hSpan hPair hZero
  have hSpacing : fat ≤ spacing := by
    have hNonneg : 0 ≤ (fat : ℤ) + (M : ℤ) := by positivity
    have hMul := mul_le_mul_of_nonneg_right hStride hNonneg
    rw [one_mul] at hMul
    have hm : (0 : ℤ) ≤ M := Int.natCast_nonneg _
    exact Int.ofNat_le.mp (by omega)
  obtain ⟨A, hCount, hCuts⟩ := R.exists_fatCoreChart hFaces hB hPos hSpan hPair fat hSpacing
  exact build A R.levels late stride hCount hStride hLate hM
    (fun j => ⟨⟨B.lower j, R.keep_fixed j (hFaces j).1⟩, R.level_count j⟩)
    (fun j x hx y hy hxy => hSpace.trans (R.spaced j x hx y hy hxy)) hCuts hZero







end ContinuousRectangleTilings


