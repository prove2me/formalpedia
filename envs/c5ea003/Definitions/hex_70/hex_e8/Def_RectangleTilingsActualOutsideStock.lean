-- Prove2me | Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
-- name    : RectangleTilingsActualOutsideStock
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:27:18.210786+00:00
-- url     : https://prove2.me/theorems/70e85f8d-9e1f-5d67-8c51-0c1085279128
-- title:
--   RectangleTilingsActualOutsideStock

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
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_b1.hex_c2.Def_RectangleTilingsUnifiedOutsideStock
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Raw outlets carry one inventory certificate. Each consumer reads its
own lower thresholds while retaining the selected original footprint. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  (L : ActualDirectionalMoviePlan U R K B0)

def stockRodMinimum (U : ActualDirectionalMovieStartup P M movie) (bankMinimum : ℕ) : ℕ :=
  max bankMinimum (max U.cap.rodMinimum U.machine.rodMinimum)

def stockRodClearance (U : ActualDirectionalMovieStartup P M movie) (bankMinimum : ℕ) : ℕ :=
  max bankMinimum (max U.cap.clearance U.machine.clearance)

def sourceStock (bankMinimum : ℕ) (A : HalfOpenLatticeBox 3) (clip : PeriodicMovieClip M movie) : Prop :=
  OutsidePortGeometry A clip U.cutoff U.machine.terminalWidth U.cap.phasePad U.machine.rawBound
    L.machine.budget.numerics.sourceGuard (stockRodMinimum U bankMinimum)
    (stockRodClearance U bankMinimum) U.machine.exteriorMinimum

theorem sourceStock_for_machine {bankMinimum : ℕ} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    (G : L.sourceStock bankMinimum A clip) :
    OutsidePortGeometry A clip U.cutoff U.machine.terminalWidth U.machine.phasePad U.machine.rawBound
      L.machine.budget.numerics.sourceGuard U.machine.rodMinimum U.machine.clearance U.machine.exteriorMinimum :=
  G.weaken_thresholds le_rfl U.cap_pad le_rfl le_rfl
    ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) le_rfl







end ContinuousRectangleTilings.ActualDirectionalMoviePlan


