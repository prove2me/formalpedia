-- Prove2me | Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
-- name    : RectangleTilingsUniformParkedCollectorCenterBudget
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:51:55.10335+00:00
-- url     : https://prove2.me/theorems/5174860e-9d7f-5f41-b533-9efd23c9f3ff
-- title:
--   RectangleTilingsUniformParkedCollectorCenterBudget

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
import Definitions.hex_8e.hex_a1.Def_RectangleTilingsActiveCollectorSeedCompiler
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_81.hex_af.Def_RectangleTilingsGroupedTargetBlockSolver
import Definitions.hex_e1.hex_08.Def_RectangleTilingsGroupedTargetBlockFamily
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select every central target budget and the common projected spine/grid
budget internally. Early packet clearances precede all physical bounds and
global counts. Later source positions consume one sourceGuard and ambient size. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

structure ParkedCollectorCenterBudget (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ)
    (K oldFat oldClear : Fin 3 → ℕ) where
  spineMinimum : ℕ
  spine_le : spineMinimum ≤ minimum
  cutoff_period : cutoff ≤ (M : ℕ)
  cap_pad : capMinimum ≤ pad
  compiler : ActiveCollectorSeedCompiler P cutoff
  fat : Fin 3 → ℕ
  clear : Fin 3 → ℕ
  late_positive : ∀ axis, 0 < fat axis ∧ 0 < clear axis
  budget : ∀ axis, GroupedPhaseBudget M a (K axis) (oldFat axis) (oldClear axis)
    (fat axis) (clear axis) oldBound (oldBound + 2 * Finset.univ.sup oldClear)
  numerics : MiddleCollectorNumerics P M movie cutoff oldBound pad physicalBound rawBound physicalCount
    sourceCount spineMinimum capMinimum (fun axis => (budget axis).C) (fun axis => (budget axis).mesh) oldClear
  target : ∀ axis : Fin 3, ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
    BoundaryGroupedBlockData minimum (middleCollectorNativeCount physicalCount) (2 * sourceCount) 1 oldBound
      (oldClear axis) (budget axis).C (budget axis).mesh (oldBound + 2 * Finset.univ.sup oldClear) B stationary ports →
    finiteRegionCharge (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)) = 0 →
    FiniteRegionTiling (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports))



end ContinuousRectangleTilings


