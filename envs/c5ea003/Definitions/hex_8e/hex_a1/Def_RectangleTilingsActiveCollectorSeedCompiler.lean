-- Prove2me | Definitions.hex_8e.hex_a1.Def_RectangleTilingsActiveCollectorSeedCompiler
-- name    : RectangleTilingsActiveCollectorSeedCompiler
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:43:24.664968+00:00
-- url     : https://prove2.me/theorems/8ea13e10-925e-5452-8ba4-7e358a07b37f
-- title:
--   RectangleTilingsActiveCollectorSeedCompiler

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
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_81.hex_af.Def_RectangleTilingsGroupedTargetBlockSolver
import Definitions.hex_e1.hex_08.Def_RectangleTilingsGroupedTargetBlockFamily
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_90.hex_5e.Def_RectangleTilingsActiveConstructedTwoEndedCollector
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Store the actual checked phase compiler once at its early cutoff.
This is constructed from the proved positive phase theorem; callers supply
original geometric seeds and the independently selected numerical target solver. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped Classical

def ActiveCollectorSeedCompiler (P : Finset (Box 4)) (cutoff : ℕ) : Prop :=
  ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), cutoff ≤ (M : ℕ) →
  ∀ {ι κ : Type} (movie : Fin 4) (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M)
    (time : ℤ) (height minimum nativeCount carrierCount oldBound oldClear C mesh frameBound : ℕ),
  ActiveCollectorPhaseSeed cutoff P M movie A physical J X K Y r time height
    minimum nativeCount carrierCount oldBound oldClear C mesh →
  oldBound + 2 * oldClear ≤ frameBound →
  (∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
    BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh frameBound B stationary ports →
    finiteRegionCharge (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports)) = 0 →
    FiniteRegionTiling (phaseTargetBlockPalette P movie r.1) (B.finsetCells \ (stationary ∪ ports))) →
  finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
  (J.disjSum K : Set (ι ⊕ κ)).PairwiseDisjoint (fun p => (actualCollectorTerminal X Y p).movieCells) →
  finiteRegionCharge P ((J.disjSum K).biUnion (fun p => (actualCollectorTerminal X Y p).movieCells)) = 0 →
  FiniteRegionTiling P (extrudedRegion movie time height
    (A.finsetCells \ (physical ∪ continuingCollectorLanes J X (actualCollectorReceive X)
      K Y (actualCollectorEmit Y) (collectorPhaseIndex M r).val)) \
    ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)).biUnion
      (fun p => (actualCollectorTerminal X Y p).movieCells))



end ContinuousRectangleTilings


