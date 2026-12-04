-- Prove2me | Theorems.hex_ce.hex_11.Thm_ContinuousRectangleTilings_SelectedLiteralPhaseWindow_singleMove_actualBlockGeometry
-- name    : ContinuousRectangleTilings.SelectedLiteralPhaseWindow.singleMove_actualBlockGeometry
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:05:50.075132+00:00
-- url     : https://prove2.me/theorems/ce1188f2-24d4-5f6b-9c8a-a890aa548df9
-- title:
--   Local block charts for an actual single-move phase window
-- statement:
--   For an aligned phase window and a literal single move, the theorem builds the local block geometry at every active or inactive period block under the stated cut, connectivity and separation hypotheses. Each block excludes precisely the native and foreign obstacles that span it and records the given inlet and outlet geometry when the move is active.
-- source:
--   Lean project Theorems/RectangleTilingsActualSingleMoveSlotGeometry.lean, lines 16–168. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and reserved geometry (lines 194–204).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Render every literal normal block of one selected phase window.
The W/E activity masks are the same masks consumed by SingleMovePhase.
All source owners and the exact stationary atlas are constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.SelectedLiteralPhaseWindow.singleMove_actualBlockGeometry
    {M : ℕ+} {movie : Fin 4} {r : CollectorPhaseGroup M} {pad : ℕ}
    (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
    (source : PeriodicMovieClip M movie) (shift : Site 3) (hPhase : source.phaseGroup = r)
    (time : ℤ) (height before after minimum bound gap depth mesh gridMesh : ℕ)
    (hMinimum : 0 < minimum) (hMesh : 0 < mesh) (hMeshGrid : mesh ≤ gridMesh) (hHeight : mesh ≤ height)
    (hTime : before + after + gap ≤ height)
    (hBefore : minimum ≤ before ∧ before ≤ bound) (hAfter : minimum ≤ after ∧ after ≤ bound)
    (hWidth : ∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ))
    (hMargin : ∀ j ≠ source.normal, A.lower j + (depth : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth : ℤ) ≤ A.upper j)
    (hMoved : ∀ j ≠ source.normal, A.lower j + (depth : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth : ℤ) ≤ A.upper j)
    (hKeep : shift source.normal = 0) (gridPhase : Site 2)
    {ι ρ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) :
    let axis := r.1
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let plane := phaseLateralBox A axis f
    let cuts := fun j => wallTrimmedGridCuts (plane.lower j) (plane.upper j) (gridPhase j) gridMesh
    let ambient := tailPrismBox time height plane
    let native := fun p => tailPrismBox time height (phaseLateralBox (W p) axis f)
    let foreign := fun p => tailPrismBox time height (phaseLateralBox (E p) axis f)
    let sourceFoot := fun b : Bool => if b then source.footprint.translate shift else source.footprint
    let z := fun k : ℕ => window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    let activeW := fun k => I.filter fun p => (W p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper axis
    let activeE := fun k => J.filter fun p => (E p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper axis
    let active := fun k => source.normalStart ≤ z k ∧ z k < source.normalStart + (source.normalLength : ℤ)
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let input := (projectedLatticeBox L.box target).reindex e
    let output := (projectedLatticeBox R.box target).reindex e
    let projected := fun B : HalfOpenLatticeBox 3 => (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    (∀ j, (gridMesh : ℤ) ≤ plane.upper j - plane.lower j) →
    (∀ p ∈ I, ∀ j, (phaseLateralBox (W p) axis f).lower j ∈ cuts j ∧ (phaseLateralBox (W p) axis f).upper j ∈ cuts j) →
    (∀ p ∈ J, ∀ j, (phaseLateralBox (E p) axis f).lower j ∈ cuts j ∧ (phaseLateralBox (E p) axis f).upper j ∈ cuts j) →
    (∀ b j q, q ∈ cuts j → q ≤ (phaseLateralBox (sourceFoot b) axis f).lower j - (depth : ℤ) ∨
      (phaseLateralBox (sourceFoot b) axis f).upper j + (depth : ℤ) ≤ q) →
    (∀ b, (sourceFoot b).IsNestedIn A) →
    (∀ b p, p ∈ I → Disjoint (sourceFoot b).finsetCells (W p).finsetCells) →
    (∀ b p, p ∈ J → Disjoint (sourceFoot b).finsetCells (E p).finsetCells) →
    (∀ k < window.n, RegionPathConnected LatticeUnitAdjacent
      (ambient.cells \ (((activeW k).biUnion fun p => (native p).finsetCells) : Set (Site 3)))) →
    (∀ k < window.n, (ambient.finsetCells \ (activeW k).biUnion (fun p => (native p).finsetCells)).Nonempty) →
    (∀ p ∈ J, (foreign p).IsNestedIn ambient ∧ (∀ j, (foreign p).lower j < (foreign p).upper j) ∧
      ProjectedRodExterior.NonspanningTwo ambient (foreign p)) →
    ((J : Set ρ).Pairwise fun p q => (E p).SeparatedBy (E q) 1) →
    (∀ p ∈ J, ∀ q ∈ I, (E p).SeparatedBy (W q) 1) →
    ∀ k < window.n, Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height
      (reindexRegion e ((projectedLatticeBox (extrudedBox movie time height A) target).finsetCells \
        (((activeW k).biUnion fun p => projected (W p)) ∪ (activeE k).biUnion (fun p => projected (E p)))))
      input output (active k)) := by sorry
