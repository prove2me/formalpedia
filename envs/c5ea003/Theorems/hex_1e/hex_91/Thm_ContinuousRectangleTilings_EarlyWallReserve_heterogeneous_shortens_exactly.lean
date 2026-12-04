-- Prove2me | Theorems.hex_1e.hex_91.Thm_ContinuousRectangleTilings_EarlyWallReserve_heterogeneous_shortens_exactly
-- name    : ContinuousRectangleTilings.EarlyWallReserve.heterogeneous_shortens_exactly
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:09:33.132584+00:00
-- url     : https://prove2.me/theorems/1e91c099-27f5-566f-8941-0a11ec14dd06
-- title:
--   Exact shortening of an exterior with several cohorts
-- statement:
--   Shorten an eligible three-dimensional exterior chart, its distinct cohort inputs and paths, and its previously held array holes by a common periodic wall reserve. The inverse stretch recovers the literal original union and finite-region charge is unchanged.
-- source:
--   Lean project Theorems/RectangleTilingsWallReservedCohortLedger.lean, lines 10–121. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–168).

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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_b2.hex_ea.Def_RectangleTilingsWallReserveCharts
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The ordinary event's full upper residual is a literal charge-preserving shortening. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings.EarlyWallReserve
end ContinuousRectangleTilings.EarlyWallReserve
open ContinuousRectangleTilings
open ContinuousRectangleTilings.EarlyWallReserve

theorem ContinuousRectangleTilings.EarlyWallReserve.heterogeneous_shortens_exactly {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (period : ℕ+) (hPeriod : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (period : ℕ))
    (A : HalfOpenLatticeBox 3) (reserve : ℤ) (hReserve : 0 ≤ reserve) (hDvd : (period : ℤ) ∣ reserve)
    (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    {κ τ : Type} [Fintype κ] [Fintype τ]
    {regFat natFat : ℤ} {region : Finset (Site 3)} (G : ExteriorFatChart regFat region)
    (input path : κ → Finset (Site 3)) (C : ∀ i, ExteriorFatChart natFat (path i))
    (first : ∀ i, Fin (C i).count)
    (F : ∀ i, CohortInputBoxChart natFat (input i) ((C i).cell (first i)))
    (oldCount : τ → ℕ) (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3)
    (hReg : 0 ≤ regFat) (hNat : 0 ≤ natFat)
    (hGCut : ∀ p, EligibleBox A (G.cell p) reserve)
    (hCCut : ∀ i p, EligibleBox A ((C i).cell p) reserve)
    (hFCut : ∀ i p, EligibleBox A ((F i).box p) reserve)
    (hOldCut : ∀ t p, EligibleBox A (old t p) reserve)
    (hOldOrd : ∀ t p j, (old t p).lower j ≤ (old t p).upper j)
    (hOldPair : Pairwise fun p q : Σ t, Fin (oldCount t) => Disjoint (old p.1 p.2).finsetCells (old q.1 q.2).finsetCells)
    (hOldSub : ∀ t p, (old t p).finsetCells ⊆ region)
    (hDis : ∀ i, Disjoint (input i) (path i))
    (hPair : Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j))
    (hOutside : ∀ i, Disjoint region (input i ∪ path i)) :
    let base := Finset.univ.biUnion fun v => (shortenBox A reserve (G.cell v)).finsetCells
    let inp (i : κ) := Finset.univ.biUnion fun v => (shortenBox A reserve ((F i).box v)).finsetCells
    let run (i : κ) := Finset.univ.biUnion fun v => (shortenBox A reserve ((C i).cell v)).finsetCells
    let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
    let holes := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (shortenBox A reserve (old t p)).finsetCells
    let large := (region \ arrays) ∪ Finset.univ.biUnion fun i => input i ∪ path i
    let small := (base \ holes) ∪ Finset.univ.biUnion fun i => inp i ∪ run i
    stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve) small = large ∧
      finiteRegionCharge Q small = finiteRegionCharge Q large := by sorry
