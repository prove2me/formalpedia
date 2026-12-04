-- Prove2me | Definitions.hex_6e.hex_da.Def_RectangleTilingsMixedEventWallRegistry
-- name    : RectangleTilingsMixedEventWallRegistry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:57:07.401594+00:00
-- url     : https://prove2.me/theorems/6eda85e5-dba8-5b0e-a7fa-80cf6b20788f
-- title:
--   RectangleTilingsMixedEventWallRegistry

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_23.hex_e2.Def_RectangleTilingsScheduledOrdinaryCutPadding
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_0b.hex_b3.Def_RectangleTilingsWallPhaseAtlas
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart

/-! Read the exact split of the stationary event history on a common atlas. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

structure WallEventAtlas {σ : Type} (Q : Finset (Box 3)) {B : HalfOpenLatticeBox 3}
    {phase : Site 3} {mesh period fat reach : ℕ} (A : WallPhaseAtlas B phase mesh period fat reach)
    (width : ℕ) (support : σ → Finset (Site 3)) (long : σ → Fin 3) where
  box : σ → HalfOpenLatticeBox 3
  contains : ∀ p, support p ⊆ (box p).finsetCells
  nested : ∀ p, (box p).IsNestedIn B
  positive : ∀ p j, (box p).lower j < (box p).upper j
  nonspanning : ∀ p, ProjectedRodExterior.NonspanningTwo B (box p)
  cuts : ∀ p j, A.Cut j ((box p).lower j) ∧ A.Cut j ((box p).upper j)
  short : ∀ p j, j ≠ long p →
    (paletteHalo (box p) 1).upper j - (paletteHalo (box p) 1).lower j ≤ (width : ℤ)
  separated : Pairwise fun p q => (box p).SeparatedBy (box q) 1
  tiling : ∀ p, FiniteRegionTiling Q ((box p).finsetCells \ support p)

namespace WallEventAtlas

variable {σ τ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
  {phase : Site 3} {mesh period fat reach width : ℕ} {A : WallPhaseAtlas B phase mesh period fat reach}
  {xs : σ → Finset (Site 3)} {ys : τ → Finset (Site 3)}
  {xLong : σ → Fin 3} {yLong : τ → Fin 3}

def of_regular (X : OrdinaryStationaryAtlas Q B phase mesh fat width xs xLong) :
    WallEventAtlas Q A width xs xLong where
  box := X.box
  contains := X.contains
  nested := X.nested
  positive := X.positive
  nonspanning := X.nonspanning
  cuts := fun p j => ⟨Or.inl (X.cuts p j).1, Or.inl (X.cuts p j).2⟩
  short := X.short
  separated := X.separated
  tiling := X.tiling

def with_width (X : WallEventAtlas Q A width xs xLong) (newWidth : ℕ) (h : width ≤ newWidth) :
    WallEventAtlas Q A newWidth xs xLong where
  box := X.box
  contains := X.contains
  nested := X.nested
  positive := X.positive
  nonspanning := X.nonspanning
  cuts := X.cuts
  short := fun p j hn => (X.short p j hn).trans (Int.ofNat_le.mpr h)
  separated := X.separated
  tiling := X.tiling

def of_enclosures (raw E : σ → HalfOpenLatticeBox 3) (long : σ → Fin 3)
    (hPos : ∀ p j, (raw p).lower j < (raw p).upper j)
    (hNest : ∀ p, (raw p).IsNestedIn (E p) ∧ (E p).IsNestedIn B ∧
      ProjectedRodExterior.NonspanningTwo B (E p))
    (hCut : ∀ p j, A.Cut j ((E p).lower j) ∧ A.Cut j ((E p).upper j))
    (hShort : ∀ p j, j ≠ long p →
      (paletteHalo (E p) 1).upper j - (paletteHalo (E p) 1).lower j ≤ (width : ℤ))
    (hSep : Pairwise fun p q => (E p).SeparatedBy (E q) 1)
    (hTile : ∀ p, FiniteRegionTiling Q ((E p).finsetCells \ (raw p).finsetCells)) :
    WallEventAtlas Q A width (fun p => (raw p).finsetCells) long where
  box := E
  contains := fun p => (hNest p).1.finsetCells_subset
  nested := fun p => (hNest p).2.1
  positive := fun p j => ((hNest p).1 j).1.trans_lt ((hPos p j).trans_le ((hNest p).1 j).2.2)
  nonspanning := fun p => (hNest p).2.2
  cuts := hCut
  short := hShort
  separated := hSep
  tiling := hTile

theorem stationCuts (X : WallEventAtlas Q A width xs xLong) (hFat : fat ≤ mesh) :
    StationaryAtlasCuts B phase mesh fat X.box :=
  StationaryAtlasCuts.of_wall_phases A hFat X.cuts

def append (X : WallEventAtlas Q A width xs xLong)
    (Y : WallEventAtlas Q A width ys yLong)
    (hCross : ∀ p q, (X.box p).SeparatedBy (Y.box q) 1) :
    WallEventAtlas Q A width (Sum.elim xs ys) (Sum.elim xLong yLong) where
  box := Sum.elim X.box Y.box
  contains := fun | .inl p => X.contains p | .inr p => Y.contains p
  nested := fun | .inl p => X.nested p | .inr p => Y.nested p
  positive := fun | .inl p => X.positive p | .inr p => Y.positive p
  nonspanning := fun | .inl p => X.nonspanning p | .inr p => Y.nonspanning p
  cuts := fun | .inl p => X.cuts p | .inr p => Y.cuts p
  short := fun | .inl p => X.short p | .inr p => Y.short p
  separated := by
    rintro (p | p) (q | q) hn
    · exact X.separated (fun h => hn (congrArg Sum.inl h))
    · exact hCross p q
    · obtain ⟨j, hj⟩ := hCross q p
      exact ⟨j, hj.symm⟩
    · exact Y.separated (fun h => hn (congrArg Sum.inr h))
  tiling := fun | .inl p => X.tiling p | .inr p => Y.tiling p



end WallEventAtlas
end ContinuousRectangleTilings.LiteralCohortTags


