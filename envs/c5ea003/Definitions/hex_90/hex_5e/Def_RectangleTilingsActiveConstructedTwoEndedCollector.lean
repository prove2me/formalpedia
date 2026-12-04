-- Prove2me | Definitions.hex_90.hex_5e.Def_RectangleTilingsActiveConstructedTwoEndedCollector
-- name    : RectangleTilingsActiveConstructedTwoEndedCollector
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:03:02.76882+00:00
-- url     : https://prove2.me/theorems/905ebbe2-d95e-5599-a4fd-5e0e8d25098b
-- title:
--   RectangleTilingsActiveConstructedTwoEndedCollector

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
import Definitions.hex_4c.hex_78.Def_RectangleTilingsUniformFourPhaseSpine
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_62.hex_23.Def_RectangleTilingsActualSpineRestoreGroupedPhysical
import Definitions.hex_15.hex_2e.Def_RectangleTilingsActualSpineSingletonPlan
import Definitions.hex_e8.hex_8c.Def_RectangleTilingsCollectorPhaseForeignRegistry
import Definitions.hex_62.hex_e0.Def_RectangleTilingsTwoEndedSingletonParkedCollector
import Definitions.hex_e0.hex_f6.Def_RectangleTilingsControlledMiddleContinuingCatalogue
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_1a.hex_48.Def_RectangleTilingsProjectedPhasePaletteFamily
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_d9.hex_3a.Def_RectangleTilingsActualContinuingLaneCatalogue
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Assemble the whole literal two-ended collector from original geometric
phase seeds. Neither native enclosures nor per-phase positive fillers are
supplied. The actual grouped target solvers are selected uniformly here;
the native spines and raw-lane positive shells are constructed internally. -/

set_option autoImplicit false
set_option maxHeartbeats 24000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped BigOperators Classical
open StraightMovieBridge

structure ActiveCollectorPhaseSeed {ι κ : Type} (cutoff : ℕ) (P : Finset (Box 4)) (M : ℕ+)
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (K : Finset κ) (Y : κ → StraightMovieBridge M movie) (r : CollectorPhaseGroup M)
    (time : ℤ) (height minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ) where
  physicalKey : Type
  finite : Fintype physicalKey
  boxes : physicalKey → HalfOpenLatticeBox 3
  pad : ℕ
  window : SelectedLiteralPhaseWindow A r pad
  fine : ℕ
  registeredGap : ℕ
  loss : ℕ
  bound : ℕ
  earlyGap : ℕ
  spineMinimum : ℕ
  capMinimum : ℕ
  physicalBound : ℕ
  spineNativeCount : ℕ
  spineForeignCount : ℕ
  guard : ℤ
  width : ℤ
  normalSize : ℤ
  hC : 0 < C
  hFine : 0 < fine
  hDiv : C ∣ fine
  hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height
  hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j
  hOrder : ∀ j, A.lower j ≤ A.upper j
  solve : ProjectedPhaseSpineAt (ContinuousRectangleTilings.phaseNativePalette P movie r.1) M fine spineMinimum capMinimum
    physicalBound (max (bound + loss + loss) oldBound) (pad + (M : ℕ)) spineNativeCount spineForeignCount
    earlyGap guard width normalSize
  hSourceCount : @Fintype.card physicalKey finite ≤ spineNativeCount
  hForeignCount : 2 * (J.card + K.card) ≤ spineForeignCount
  hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount
  hCarrierCount : 2 * (J.card + K.card) ≤ carrierCount
  hPad : capMinimum ≤ pad
  hGap : 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap
  hRegisteredGuard : guard ≤ (registeredGap : ℤ)
  hRegisteredClip : 3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) ≤ registeredGap
  hRegisteredZero : (0 : ℤ) ≤ registeredGap
  hNormal : normalSize ≤ window.finish - window.start
  hTransverse : ∀ j ≠ r.1, width ≤ A.upper j - A.lower j
  hBoxNest : ∀ i, (boxes i).IsNestedIn A
  hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
    (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ)
  hBoxWalls : ∀ i j, ((boxes i).lower j = A.lower j ∨ guard ≤ (boxes i).lower j - A.lower j) ∧
    ((boxes i).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes i).upper j)
  hBoxPair : Pairwise fun i k => (boxes i).SeparatedBy (boxes k) guard
  hBoxClip : ∀ i p, p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)) → (boxes i).SeparatedBy ((actualCollectorTerminal X Y) p).footprint guard
  hClip : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ((actualCollectorTerminal X Y) p).footprint.IsNestedIn A ∧
    (time ≤ ((actualCollectorTerminal X Y) p).start ∧ ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) ≤ time + (height : ℤ)) ∧
    (if (actualCollectorUpper (ι := ι) (κ := κ)) p then ((actualCollectorTerminal X Y) p).start + (((actualCollectorTerminal X Y) p).width : ℤ) = time + (height : ℤ) else ((actualCollectorTerminal X Y) p).start = time) ∧
    (minimum ≤ ((actualCollectorTerminal X Y) p).width ∧ ((actualCollectorTerminal X Y) p).width ≤ oldBound) ∧
    (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, (minimum : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ∧
    ((actualCollectorTerminal X Y) p).footprint.upper j - ((actualCollectorTerminal X Y) p).footprint.lower j ≤ (oldBound : ℤ)) ∧
    (∀ j ≠ ((actualCollectorTerminal X Y) p).normal, A.lower j + (oldClear : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
    ((actualCollectorTerminal X Y) p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j)
  hClipWalls : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ((actualCollectorTerminal X Y) p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))
  hClipSpineWalls : ∀ p ∈ ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)), ∀ j ≠ ((actualCollectorTerminal X Y) p).normal,
    A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ ((actualCollectorTerminal X Y) p).footprint.lower j ∧
    ((actualCollectorTerminal X Y) p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j
  hClipPair : (((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)) : Set (ι ⊕ κ)).Pairwise fun p q => (actualCollectorUpper (ι := ι) (κ := κ)) p = (actualCollectorUpper (ι := ι) (κ := κ)) q →
    ((actualCollectorTerminal X Y) p).footprint.SeparatedBy ((actualCollectorTerminal X Y) q).footprint
    (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))
  hPhysicalSub : physical ⊆ (@Finset.univ physicalKey finite).biUnion (fun i => (boxes i).finsetCells)
  hPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
    (((@Finset.univ physicalKey finite).biUnion fun i => (boxes i).finsetCells) \ physical)
  hLoss : loss = cutoff + 3 * fine + 2 * (pad + (M : ℕ)) + (cutoff + (M : ℕ)) + (M : ℕ) * (cutoff + 1)
  hPeriod : (M : ℕ) ∣ height
  hFineM : (M : ℕ) ∣ fine
  hFloor : 4 * C ≤ fine
  hSpan : ∀ j ≠ r.1, (fine : ℤ) ≤ A.upper j - A.lower j
  hWindow : 2 * (((M : ℕ) * (cutoff + 1) : ℕ) : ℤ) ≤ window.finish - window.start
  hRawNest : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ((fun p => (continuingLaneClip X Y p).footprint) p).IsNestedIn A
  hRawWidth : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j, (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j
  hRawShort : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p, ((fun p => (continuingLaneClip X Y p).footprint) p).upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).lower j ≤ (bound : ℤ)
  hOwnWall : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r),
    (((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) = A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p)) ∧
    (((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p) = A.upper ((fun p => (continuingLaneClip X Y p).normal) p) ∨ (cutoff : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p))
  hFarOwn : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), (fun p => (continuingLaneClip X Y p).normal) p ≠ r.1 →
    ((cutoff + 3 * fine : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower ((fun p => (continuingLaneClip X Y p).normal) p) - A.lower ((fun p => (continuingLaneClip X Y p).normal) p) ∨
    ((cutoff + 3 * fine : ℕ) : ℤ) ≤ A.upper ((fun p => (continuingLaneClip X Y p).normal) p) - ((fun p => (continuingLaneClip X Y p).footprint) p).upper ((fun p => (continuingLaneClip X Y p).normal) p)
  hRawShortWalls : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ j ≠ (fun p => (continuingLaneClip X Y p).normal) p,
    ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ ((fun p => (continuingLaneClip X Y p).footprint) p).lower j - A.lower j ∧
    ((3 * fine + earlyGap + loss : ℕ) : ℤ) ≤ A.upper j - ((fun p => (continuingLaneClip X Y p).footprint) p).upper j
  hRawPair : ((actualCollectorContinuingIndex J X K Y r) : Set (ι ⊕ κ)).Pairwise fun p q => ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy ((fun p => (continuingLaneClip X Y p).footprint) q) ((6 * C + 1 + loss + loss : ℕ) : ℤ)
  hRawRegistry : ∀ p ∈ (actualCollectorContinuingIndex J X K Y r), ∀ q ∈ (@Finset.univ physicalKey finite).disjSum ((J.disjSum K).filter (fun p => (actualCollectorTerminal X Y p).phaseGroup = r)),
    ((fun p => (continuingLaneClip X Y p).footprint) p).SeparatedBy (Sum.elim boxes (fun b => ((actualCollectorTerminal X Y) b).footprint) q) ((registeredGap + loss : ℕ) : ℤ)



end ContinuousRectangleTilings


