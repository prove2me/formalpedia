-- Prove2me | Definitions.hex_02.hex_d6.Def_RectangleTilingsParkedCollectorCenterFromPositions
-- name    : RectangleTilingsParkedCollectorCenterFromPositions
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:01:57.850731+00:00
-- url     : https://prove2.me/theorems/02d69fc4-358a-58e8-bec7-637422b06549
-- title:
--   RectangleTilingsParkedCollectorCenterFromPositions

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
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A real central collector from the original globally parked left/right
keys. Machine outputs may be included in either original sum of keys.
Only literal source/physical positions and their true charge are supplied;
all per-axis numerical data and all phase fillings are derived internally. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section
namespace ContinuousRectangleTilings
open StraightMovieBridge
open scoped BigOperators Classical

structure ParkedCollectorCenterPositions {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {cutoff minimum capMinimum a oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (B : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum a oldBound pad physicalBound rawBound
      physicalCount sourceCount kb oldFat oldClear)
    {ι κ υ : Type} [Fintype υ] {start finish : ℤ} (C : LiteralMovieChronology start finish M)
    (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (boxes : υ → HalfOpenLatticeBox 3) : Prop where
  hCount : C.count = 3 * (M : ℕ)
  hAmbient : ∀ j, (B.numerics.ambientMinimum : ℤ) ≤ A.upper j - A.lower j
  hClock : ∀ k < C.count, B.numerics.movieMinimum ≤ (C.cell k).width
  hLeft : ∀ p ∈ J, (X p).arrival = (C.cell (actualCollectorReceive X p)).lower ∧
    (X p).arrivalWidth ≤ (C.cell (actualCollectorReceive X p)).width
  hRight : ∀ p ∈ K, (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper ∧
    (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width
  hLeftWidth : ∀ p ∈ J, minimum ≤ (X p).arrivalWidth ∧ (X p).arrivalWidth ≤ oldBound
  hRightWidth : ∀ p ∈ K, minimum ≤ (Y p).outgoing.width ∧ (Y p).outgoing.width ≤ oldBound
  hPhysicalCount : Fintype.card υ ≤ physicalCount
  hSources : J.card + K.card ≤ sourceCount
  hBoxNest : ∀ i, (boxes i).IsNestedIn A
  hBoxSize : ∀ i j, (B.spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
    (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ)
  hBoxWall : ∀ i j,
    ((boxes i).lower j = A.lower j ∨ (B.numerics.sourceGuard : ℤ) ≤ (boxes i).lower j - A.lower j) ∧
    ((boxes i).upper j = A.upper j ∨ (B.numerics.sourceGuard : ℤ) ≤ A.upper j - (boxes i).upper j)
  hBoxPair : Pairwise fun i j => (boxes i).SeparatedBy (boxes j) (B.numerics.sourceGuard : ℤ)
  hNest : ∀ p ∈ J.disjSum K, (continuingLaneClip X Y p).footprint.IsNestedIn A
  hNormalPositive : ∀ p ∈ J.disjSum K,
    (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal <
    (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal
  hShort : ∀ p ∈ J.disjSum K, ∀ j ≠ (continuingLaneClip X Y p).normal,
    ((max cutoff minimum : ℕ) : ℤ) ≤ (continuingLaneClip X Y p).footprint.upper j -
    (continuingLaneClip X Y p).footprint.lower j ∧
    (continuingLaneClip X Y p).footprint.upper j - (continuingLaneClip X Y p).footprint.lower j ≤
    ((min rawBound oldBound : ℕ) : ℤ)
  hShortWall : ∀ p ∈ J.disjSum K, ∀ j ≠ (continuingLaneClip X Y p).normal,
    (B.numerics.sourceGuard : ℤ) ≤ (continuingLaneClip X Y p).footprint.lower j - A.lower j ∧
    (B.numerics.sourceGuard : ℤ) ≤ A.upper j - (continuingLaneClip X Y p).footprint.upper j
  hOwnWall : ∀ p ∈ J.disjSum K,
    ((continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal = A.lower (continuingLaneClip X Y p).normal ∨
    ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
    (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal - A.lower (continuingLaneClip X Y p).normal) ∧
    ((continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal = A.upper (continuingLaneClip X Y p).normal ∨
    ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤
    A.upper (continuingLaneClip X Y p).normal - (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal)
  hFar : ∀ p ∈ J.disjSum K,
    (B.numerics.sourceGuard : ℤ) ≤ (continuingLaneClip X Y p).footprint.lower (continuingLaneClip X Y p).normal - A.lower (continuingLaneClip X Y p).normal ∨
    (B.numerics.sourceGuard : ℤ) ≤ A.upper (continuingLaneClip X Y p).normal - (continuingLaneClip X Y p).footprint.upper (continuingLaneClip X Y p).normal
  hPair : (J.disjSum K : Set (ι ⊕ κ)).Pairwise fun p q =>
    (continuingLaneClip X Y p).footprint.SeparatedBy (continuingLaneClip X Y q).footprint (B.numerics.sourceGuard : ℤ)
  hSourceBox : ∀ p ∈ J.disjSum K, ∀ i,
    (continuingLaneClip X Y p).footprint.SeparatedBy (boxes i) (B.numerics.sourceGuard : ℤ)
  hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells)
  hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
    ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical)



end ContinuousRectangleTilings


