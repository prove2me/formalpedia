-- Prove2me | Theorems.hex_c6.hex_f2.Thm_ContinuousRectangleTilings_actualNativeSlice_charge_eq_ambient
-- name    : ContinuousRectangleTilings.actualNativeSlice_charge_eq_ambient
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:39:29.018194+00:00
-- url     : https://prove2.me/theorems/c6f2f46d-b3b0-5e1e-996a-08c9b6542829
-- title:
--   Projected charge of the actual native inventory slice
-- statement:
--   If the four-dimensional ambient domain minus its disjoint directional holes has zero charge, the regular physical inventory at each slice of the selected band has the projected charge of the entire ambient footprint.
-- source:
--   Lean project Theorems/RectangleTilingsActualNativeFirstSlice.lean, lines 49–148. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–168).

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Derive the native input charge from the whole original physical residual. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.actualNativeSlice_charge_eq_ambient
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) {ι : Type}
    (M g0 B0 G : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (band : EventInterval) (z : ℤ)
    (hz : A.lower movie ≤ z ∧ z < A.upper movie)
    (hBand : band.lower ≤ z ∧ z < band.upper)
    (hGeom : ∀ i ∈ I, DirectionalHoleAdmissible A (B i) movie M g0 B0 G (kind i))
    (hPair : (I : Set ι).PairwiseDisjoint fun i => (B i).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun i => (B i).finsetCells)) = 0) :
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let len (i : ι) := ((B i).upper movie - (B i).lower movie).toNat
    let F (i : ι) := (projectedLatticeBox (B i) movie).finsetCells
    finiteRegionCharge (deleteAxisPalette P movie) (projectedRegionSlice movie z
      (S.biUnion fun i => extrudedRegion movie ((B i).lower movie) (len i) (F i))) =
      finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox A movie).finsetCells := by sorry
