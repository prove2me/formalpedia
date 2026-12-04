-- Prove2me | Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
-- name    : RectangleTilingsUniformMiddleCollectorNumerics
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:22:27.532014+00:00
-- url     : https://prove2.me/theorems/14467bd2-6caa-54db-b579-c46b16426b3b
-- title:
--   RectangleTilingsUniformMiddleCollectorNumerics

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
import Definitions.hex_90.hex_5e.Def_RectangleTilingsActiveConstructedTwoEndedCollector
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_94.hex_d1.Def_RectangleTilingsTwoWindowGridPhase
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_1a.hex_48.Def_RectangleTilingsProjectedPhasePaletteFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The scalar middle-collector budget is chosen from the actual finite target
budgets before source clearances and ambient size. The raw normal cutoff and
phase pad remain early; only transverse room and the one far normal endpoint
use the late source guard. Native spine solvers are constructed uniformly. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

def middleCollectorNativeCount (physicalCount : ℕ) : ℕ :=
  8 * (physicalCount + 8) + 1 + physicalCount + 32

def middleCollectorLoss (cutoff M fine pad : ℕ) : ℕ :=
  cutoff + 3 * fine + 2 * (pad + M) + (cutoff + M) + M * (cutoff + 1)

structure MiddleCollectorNumerics (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (cutoff oldBound pad physicalBound rawBound physicalCount sourceCount spineMinimum capMinimum : ℕ)
    (cellSize meshSize oldClear : Fin 3 → ℕ) where
  fine : ℕ+
  loss : ℕ
  earlyGap : ℕ
  registeredGap : ℕ
  sourceGuard : ℕ
  movieMinimum : ℕ
  ambientMinimum : ℕ
  guard : ℤ
  width : ℤ
  normalSize : ℤ
  guard_positive : 0 < guard
  width_positive : 0 < width
  normal_positive : 0 < normalSize
  loss_eq : loss = middleCollectorLoss cutoff M fine pad
  fine_period : (M : ℕ) ∣ (fine : ℕ)
  fine_cell : ∀ axis, cellSize axis ∣ (fine : ℕ) ∧ 4 * cellSize axis ≤ (fine : ℕ)
  gap : ∀ axis, 3 * meshSize axis + 3 * cellSize axis + 1 + oldClear axis ≤ earlyGap
  registered_guard : guard ≤ (registeredGap : ℤ)
  registered_clip : ∀ axis,
    3 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis ≤ registeredGap
  source_positive : 0 < sourceGuard
  source_pair : ∀ axis, 6 * cellSize axis + 1 + loss + loss ≤ sourceGuard
  source_same_face : ∀ axis,
    6 * meshSize axis + 6 * cellSize axis + 1 + oldClear axis + oldClear axis ≤ sourceGuard
  source_registry : registeredGap + loss ≤ sourceGuard
  source_short_wall : 3 * (fine : ℕ) + earlyGap + loss ≤ sourceGuard
  source_far : cutoff + 3 * (fine : ℕ) ≤ sourceGuard
  source_physical : guard ≤ (sourceGuard : ℤ)
  movie_positive : 0 < movieMinimum
  movie_height : ∀ axis, 2 * meshSize axis + 6 * cellSize axis + 1 ≤ movieMinimum
  lateral : ∀ axis, 5 * meshSize axis + 8 * cellSize axis ≤ ambientMinimum
  fine_room : (fine : ℕ) ≤ ambientMinimum
  transverse_room : width ≤ (ambientMinimum : ℤ)
  normal_room : 2 * ((pad : ℤ) + (M : ℤ)) + normalSize ≤ (ambientMinimum : ℤ)
  entering_room : 2 * ((pad : ℤ) + (M : ℤ)) +
    2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ (ambientMinimum : ℤ)
  cap_room : 2 * ((pad : ℤ) + (M : ℤ)) < (ambientMinimum : ℤ)
  solve : ∀ axis, ProjectedPhaseSpineAt (phaseNativePalette P movie axis) M fine spineMinimum capMinimum
    physicalBound (max (rawBound + loss + loss) oldBound) (pad + (M : ℕ)) physicalCount (2 * sourceCount)
    earlyGap guard width normalSize



end ContinuousRectangleTilings


