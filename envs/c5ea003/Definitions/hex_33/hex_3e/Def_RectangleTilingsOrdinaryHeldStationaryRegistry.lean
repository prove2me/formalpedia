-- Prove2me | Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
-- name    : RectangleTilingsOrdinaryHeldStationaryRegistry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:53:30.916235+00:00
-- url     : https://prove2.me/theorems/333e693d-c569-5181-b506-3bed4b20fc00
-- title:
--   RectangleTilingsOrdinaryHeldStationaryRegistry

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_60.hex_07.Def_RectangleTilingsCohortHoldingRooms
import Definitions.hex_72.hex_65.Def_RectangleTilingsOrdinaryStationaryFamily
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Combine literal held rooms with positive enclosures of stationary rods. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace LiteralCohortTags

/-- Data passed to the ordinary event for a fixed stationary registry.
With grouped held arrays, the literal room stays one obstacle. -/
structure OrdinaryStationaryAtlas {σ : Type}
    (Q : Finset (Box 3)) (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat width : ℕ)
    (actual : σ → Finset (Site 3)) (long : σ → Fin 3) where
  box : σ → HalfOpenLatticeBox 3
  contains : ∀ p, actual p ⊆ (box p).finsetCells
  nested : ∀ p, (box p).IsNestedIn B
  positive : ∀ p j, (box p).lower j < (box p).upper j
  nonspanning : ∀ p, ProjectedRodExterior.NonspanningTwo B (box p)
  cuts : ∀ p j, IsCoarseAtlasCut B phase mesh fat j ((box p).lower j) ∧
    IsCoarseAtlasCut B phase mesh fat j ((box p).upper j)
  short : ∀ p j, j ≠ long p →
    (paletteHalo (box p) 1).upper j - (paletteHalo (box p) 1).lower j ≤ (width : ℤ)
  separated : Pairwise fun p q => (box p).SeparatedBy (box q) 1
  tiling : ∀ p, FiniteRegionTiling Q ((box p).finsetCells \ actual p)

namespace OrdinaryStationaryAtlas

variable {σ τ : Type} {Q : Finset (Box 3)} {B : HalfOpenLatticeBox 3}
  {phase : Site 3} {mesh fat width : ℕ}
  {xs : σ → Finset (Site 3)} {ys : τ → Finset (Site 3)}
  {xLong : σ → Fin 3} {yLong : τ → Fin 3}

/-- Append two disjoint stationary families, including already positively
tileable held-room complements. The combined station mask is their union. -/
def append (X : OrdinaryStationaryAtlas Q B phase mesh fat width xs xLong)
    (Y : OrdinaryStationaryAtlas Q B phase mesh fat width ys yLong)
    (hCross : ∀ p q, (X.box p).SeparatedBy (Y.box q) 1) :
    OrdinaryStationaryAtlas Q B phase mesh fat width (Sum.elim xs ys) (Sum.elim xLong yLong) where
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

theorem appendedMask [Fintype σ] [Fintype τ] :
    Finset.univ.biUnion (Sum.elim xs ys) =
      Finset.univ.biUnion xs ∪ Finset.univ.biUnion ys := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨p | p, hp⟩
    · exact Or.inl ⟨p, hp⟩
    · exact Or.inr ⟨p, hp⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨.inl p, hp⟩
    · exact ⟨.inr p, hp⟩

end OrdinaryStationaryAtlas
end LiteralCohortTags
end ContinuousRectangleTilings


