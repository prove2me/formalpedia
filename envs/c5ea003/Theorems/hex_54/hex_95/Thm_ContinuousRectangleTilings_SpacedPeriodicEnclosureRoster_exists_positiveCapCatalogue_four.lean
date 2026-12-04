-- Prove2me | Theorems.hex_54.hex_95.Thm_ContinuousRectangleTilings_SpacedPeriodicEnclosureRoster_exists_positiveCapCatalogue_four
-- name    : ContinuousRectangleTilings.SpacedPeriodicEnclosureRoster.exists_positiveCapCatalogue_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:09:13.323061+00:00
-- url     : https://prove2.me/theorems/5495bdd8-6cb9-5b86-a487-efae9adcc79f
-- title:
--   Positive tiling of a cap core, collars and neutral stock
-- statement:
--   Given a nonempty wide primitive cover, compatible collar outlets and positive neutral stock in a spaced enclosure layout, there is an indexed family of actual upper-cap outlets within the cap minus the reserved base cells. The remaining region has a finite tiling by the input palette, with the specified outlet width and clearance bounds and avoidance of every nonemitting enclosure.
-- source:
--   Lean project Theorems/RectangleTilingsSpacedCapCatalogueAssembly.lean, lines 119–385. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, geometric directional filling (lines 194–204).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_5b.hex_e5.Def_RectangleTilingsSpacedCapCatalogueAssembly
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_78.hex_82.Def_RectangleTilingsSpacedCapCollarCatalogue
import Definitions.hex_12.hex_1f.Def_RectangleTilingsRosteredPositiveCapCore
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Combine the exact wide core and actual positive collar catalogue in
one cap tiling while retaining each source's geometry and ownership. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings
open ProjectedArray StationaryColumnCollar
open scoped Classical

section
namespace ContinuousRectangleTilings.SpacedPeriodicEnclosureRoster
end ContinuousRectangleTilings.SpacedPeriodicEnclosureRoster
open ContinuousRectangleTilings
open ContinuousRectangleTilings.SpacedPeriodicEnclosureRoster

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M : ℕ+} {margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)

theorem ContinuousRectangleTilings.SpacedPeriodicEnclosureRoster.exists_positiveCapCatalogue_four {P : Finset (Box 4)}
    {C : ℕ} (hC : 0 < C) (emit : PrimitiveCapOutletEmitter P M C)
    (movie : Fin 4) (start : ℤ) (height wall far guard transverseGuard space portBudget coreWidth splitLimit : ℕ)
    (H : AuxiliaryBasePrimitiveCover M coreWidth splitLimit (cohortCommonExterior B I R.outer))
    (hNonempty : 0 < H.count)
    (hWide : ∀ p j, j ≠ H.normal p →
      (((2 * max C guard + 2 * C + (M : ℕ)) +
        endpointAvoidanceWidth portBudget M (guard + C + (M : ℕ)) : ℕ) : ℤ) ≤
          (H.box p).upper j - (H.box p).lower j)
    (hCoreWidth : 0 < coreWidth) (hWallPos : 0 < wall)
    (hCoreNormal : ∀ p, let j := H.normal p
      (H.box p).NormalWallMargins B j wall ∧ (wall : ℤ) ≤ (H.box p).upper j - (H.box p).lower j ∧
      ((far : ℤ) ≤ (H.box p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (H.box p).upper j))
    (hTime : 2 * C + (M : ℕ) ≤ height)
    (hFaces : ∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j)
    (hWallSpacing : wall ≤ spacing) (hWallMargin : wall ≤ margin)
    (hSpaceMargin : space ≤ margin) (hTransverseGuard : transverseGuard ≤ guard)
    (hRoomFar : ∀ j, ((margin + endpointAvoidanceWidth budget M spacing : ℕ) : ℤ) + 2 * (far : ℤ) ≤ B.upper j - B.lower j)
    (hOuterPair : (I : Set ι).PairwiseDisjoint fun p => (R.outer p).finsetCells)
    (emitting : ι → Bool) (D : R.CollarKey emitting → HalfOpenLatticeBox 4)
    (hCount : Fintype.card (R.CollarKey emitting) + splitLimit ≤ portBudget)
    (hInner : ∀ p ∈ I, emitting p = true → ∀ j, (wall : ℤ) ≤ (X p).upper j - (X p).lower j)
    (hInnerPos : ∀ p ∈ I, ∀ j, (X p).lower j < (X p).upper j)
    (hCollarShape : ∀ f, let n := f.2.val.1
      let i := movie.succAbove n
      let a := annularGridInterval (R.outer f.1.val) (X f.1.val) n (some f.2.val.2)
      (D f).lower i = a.1 ∧ (D f).upper i = a.2 ∧ (margin : ℤ) ≤ (D f).upper i - (D f).lower i ∧
      (M : ℤ) ∣ (D f).upper i - (D f).lower i ∧ (D f).upper movie = start + (height : ℤ) ∧
      (∀ j ≠ i, (C : ℤ) ≤ (D f).upper j - (D f).lower j ∧ (D f).upper j - (D f).lower j < (C : ℤ) + (M : ℤ)))
    (hCollarEarly : ∀ f j, j ≠ f.2.val.1 →
      (R.outer f.1.val).lower j + (transverseGuard : ℤ) ≤ (D f).lower (movie.succAbove j) ∧
      (D f).upper (movie.succAbove j) + (transverseGuard : ℤ) ≤ (R.outer f.1.val).upper j)
    (hCollarHelp : ∀ f, let j := nextAxis f.2.val.1
      (R.outer f.1.val).lower j + (guard : ℤ) ≤ (D f).lower (movie.succAbove j) ∧
      (D f).upper (movie.succAbove j) + (guard : ℤ) ≤ (R.outer f.1.val).upper j)
    (hCollarNest : ∀ f, (projectedLatticeBox (D f) movie).IsNestedIn (R.outer f.1.val))
    (hCollarClear : ∀ f p, p ∈ I → (projectedLatticeBox (D f) movie).SeparatedBy (X p) (space : ℤ))
    (hCollarPair : Pairwise fun p q => (projectedLatticeBox (D p) movie).SeparatedBy (projectedLatticeBox (D q) movie) (guard : ℤ))
    (hCollarIn : Finset.univ.biUnion (fun p => (D p).finsetCells) ⊆ R.collarLayer movie start height)
    (hCollarTile : FiniteRegionTiling P (R.collarLayer movie start height \ Finset.univ.biUnion (fun p => (D p).finsetCells)))
    (reserved : Finset (Site 3)) (hReserved : reserved ⊆ I.biUnion fun p => (X p).finsetCells)
    (hNeutral : FiniteRegionTiling P (extrudedRegion movie start height ((I.biUnion fun p => (X p).finsetCells) \ reserved))) :
    ∃ E : PositiveCapCatalogue (P := P) (M := M) (I := I) (B := B) (X := X)
      movie start height C wall far guard transverseGuard space portBudget reserved,
      ∀ p r, r ∈ I → emitting r = false → (E.ports.footprint p).SeparatedBy (R.outer r) 0 := by sorry
