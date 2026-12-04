-- Prove2me | Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
-- name    : RectangleTilingsAttachExteriorCharts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:55:56.96484+00:00
-- url     : https://prove2.me/theorems/e557fe2e-0e1d-54ea-8f81-969457f49e25
-- title:
--   RectangleTilingsAttachExteriorCharts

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
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_06.hex_d3.Def_RectangleTilingsLocalCohortExterior
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Join exceptional local charts to a connected coarse exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

structure ExteriorFatChart (fat : ℤ) (region : Finset (Site 3)) where
  count : ℕ
  cell : Fin count → HalfOpenLatticeBox 3
  root : Fin count
  cover : (Finset.univ.biUnion fun v => (cell v).finsetCells) = region
  disjoint : Pairwise fun v w => Disjoint (cell v).cells (cell w).cells
  width : ∀ v j, fat ≤ (cell v).upper j - (cell v).lower j
  connected : ∀ v, Relation.ReflTransGen (fun u v => FatRectangularFaceAdjacent fat (cell u) (cell v)) root v

namespace ExteriorFatChart

variable {fat : ℤ} {region : Finset (Site 3)}

theorem cell_subset (A : ExteriorFatChart fat region) (v : Fin A.count) : (A.cell v).finsetCells ⊆ region := by
  intro x hx
  exact A.cover ▸ Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩







end ExteriorFatChart
end ContinuousRectangleTilings


