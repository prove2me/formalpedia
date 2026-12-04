-- Prove2me | Definitions.hex_5b.hex_e5.Def_RectangleTilingsSpacedCapCatalogueAssembly
-- name    : RectangleTilingsSpacedCapCatalogueAssembly
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:03:38.870781+00:00
-- url     : https://prove2.me/theorems/5be5af9e-a02a-5857-b614-87d0b365909a
-- title:
--   RectangleTilingsSpacedCapCatalogueAssembly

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
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_12.hex_1f.Def_RectangleTilingsRosteredPositiveCapCore
import Definitions.hex_b7.hex_b1.Def_RectangleTilingsSpacedEnclosureCapCore
import Definitions.hex_78.hex_82.Def_RectangleTilingsSpacedCapCollarCatalogue
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Combine the exact wide core and actual positive collar catalogue in
one cap tiling while retaining each source's geometry and ownership. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray StationaryColumnCollar
open scoped Classical

namespace SpacedPeriodicEnclosureRoster

variable {ι : Type} {I : Finset ι} {B : HalfOpenLatticeBox 3} {X : ι → HalfOpenLatticeBox 3}
  {fixed : Fin 3 → Finset ℤ} {M : ℕ+} {margin spacing budget : ℕ}
  (R : SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget)






structure PositiveCapCatalogue {P : Finset (Box 4)} (movie : Fin 4) (start : ℤ) (height C wall far guard help space portBudget : ℕ)
    (reserved : Finset (Site 3)) where
  channels : Finset (Site 4)
  ports : LiteralMoviePorts M movie (start + (height : ℤ)) (C + (M : ℕ)) portBudget true channels
  positive : 0 < ports.count
  widths : ∀ p j, j ≠ ports.normal p → (C : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j
  pair : Pairwise fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) (guard : ℤ)
  transverse : ∀ p j, movie.succAbove j ≠ ports.normal p →
    B.lower j + (help : ℤ) ≤ (ports.footprint p).lower j ∧ (ports.footprint p).upper j + (help : ℤ) ≤ B.upper j
  helper : Fin ports.count → Fin 3
  helper_clear : ∀ p, let j := helper p
    B.lower j + (guard : ℤ) ≤ (ports.footprint p).lower j ∧ (ports.footprint p).upper j + (guard : ℤ) ≤ B.upper j
  normal : ∀ p j, movie.succAbove j = ports.normal p →
    (ports.footprint p).NormalWallMargins B j wall ∧ (wall : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
    ((far : ℤ) ≤ (ports.footprint p).lower j - B.lower j ∨ (far : ℤ) ≤ B.upper j - (ports.footprint p).upper j)
  clear_stock : ∀ p q, q ∈ I → (ports.footprint p).SeparatedBy (X q) (space : ℤ)
  inside : channels ⊆ extrudedRegion movie start height (B.finsetCells \ reserved)
  tile : FiniteRegionTiling P (extrudedRegion movie start height (B.finsetCells \ reserved) \ channels)



end SpacedPeriodicEnclosureRoster
end ContinuousRectangleTilings


