-- Prove2me | Theorems.hex_12.hex_d6.Thm_ContinuousRectangleTilings_ControlledMiddleContinuingCatalogue_exists_activeSingletonPhase
-- name    : ContinuousRectangleTilings.ControlledMiddleContinuingCatalogue.exists_activeSingletonPhase
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:46:57.358529+00:00
-- url     : https://prove2.me/theorems/12d6b46f-69ac-58e3-ac80-6a834261c45e
-- title:
--   A positive singleton collector phase from continuing-lane data
-- statement:
--   For a controlled catalogue of continuing rods, literal terminal clips and an aligned phase window, the theorem uses a projected spine builder to obtain a singleton-source collector phase. Its native projected complement is positively tiled under the stated width, guard, charge and patch assumptions.
-- source:
--   Lean project Theorems/RectangleTilingsActiveMiddlePhaseApplication.lean, lines 20–151. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local assembly (lines 194–204).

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_1a.hex_48.Def_RectangleTilingsProjectedPhasePaletteFamily
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_70.hex_f2.Def_RectangleTilingsMiddleContinuingCatalogue
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual counted spine and target-block geometry for one middle
collector phase. All foreign keys are original continuing/terminal tags.
The only supplied positive patch restores real grouped physical rooms;
the native cap-and-middle filler itself is constructed by the spine. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section
section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings
open scoped Classical

theorem ContinuousRectangleTilings.ControlledMiddleContinuingCatalogue.exists_activeSingletonPhase
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ε υ τ : Type} [Fintype υ] (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (I : Finset ε) (raw : ε → HalfOpenLatticeBox 3) (own helper : ε → Fin 3)
    (boxes : υ → HalfOpenLatticeBox 3) (physical : Finset (Site 3))
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool)
    (r : CollectorPhaseGroup M) (pad : ℕ) (window : SelectedLiteralPhaseWindow A r pad)
    (time : ℤ) (height C mesh fine registeredGap loss bound earlyGap : ℕ)
    (D : ControlledMiddleContinuingCatalogue P M movie A I raw own
      (Finset.univ.disjSum (S.filter (fun p => (clip p).phaseGroup = r))) (Sum.elim boxes (fun p => (clip p).footprint)) r window time height
      C fine registeredGap loss bound earlyGap)
    (minimum spineMinimum capMinimum physicalBound spineNativeCount spineForeignCount
      nativeCount carrierCount oldBound oldClear : ℕ) (guard width normalSize : ℤ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (hOrder : ∀ j, A.lower j ≤ A.upper j)
    (solve : ProjectedPhaseSpineAt (phaseNativePalette P movie r.1) M fine spineMinimum capMinimum
      physicalBound (max (bound + loss + loss) oldBound) (pad + (M : ℕ)) spineNativeCount spineForeignCount
      earlyGap guard width normalSize)
    (hSourceCount : Fintype.card υ ≤ spineNativeCount)
    (hForeignCount : I.card + S.card ≤ spineForeignCount)
    (hNativeCount : 8 * (spineNativeCount + 8) + 1 + spineNativeCount + 32 ≤ nativeCount)
    (hCarrierCount : I.card + S.card ≤ carrierCount) (hPad : capMinimum ≤ pad)
    (hGap : 3 * mesh + 3 * C + 1 + oldClear ≤ earlyGap)
    (hRegisteredGuard : guard ≤ (registeredGap : ℤ))
    (hRegisteredClip : 3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) ≤ registeredGap)
    (hRegisteredZero : (0 : ℤ) ≤ registeredGap)
    (hNormal : normalSize ≤ window.finish - window.start)
    (hTransverse : ∀ j ≠ r.1, width ≤ A.upper j - A.lower j)
    (hBoxNest : ∀ i, (boxes i).IsNestedIn A)
    (hBoxSize : ∀ i j, (spineMinimum : ℤ) ≤ (boxes i).upper j - (boxes i).lower j ∧
      (boxes i).upper j - (boxes i).lower j ≤ (physicalBound : ℤ))
    (hBoxWalls : ∀ i j, ((boxes i).lower j = A.lower j ∨ guard ≤ (boxes i).lower j - A.lower j) ∧
      ((boxes i).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes i).upper j))
    (hBoxPair : Pairwise fun i k => (boxes i).SeparatedBy (boxes k) guard)
    (hBoxClip : ∀ i p, p ∈ (S.filter (fun p => (clip p).phaseGroup = r)) → (boxes i).SeparatedBy (clip p).footprint guard)
    (hClip : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j))
    (hClipWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ)))
    (hClipSpineWalls : ∀ p ∈ (S.filter (fun p => (clip p).phaseGroup = r)), ∀ j ≠ (clip p).normal,
      A.lower j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + ((3 * fine + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hClipPair : ((S.filter (fun p => (clip p).phaseGroup = r)) : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ)))
    (hPhysicalSub : physical ⊆ Finset.univ.biUnion (fun i => (boxes i).finsetCells))
    (hPatch : FiniteRegionTiling (deleteAxisPalette P movie)
      ((Finset.univ.biUnion fun i => (boxes i).finsetCells) \ physical))
    (hCharge : finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0)
    (hHelper : ∀ p ∈ I, helper p ≠ r.1 ∧
      (M : ℤ) ∣ (D.data.E p).upper (helper p) - (D.data.E p).lower (helper p)) :
    ∃ F : SingletonParkedCollectorPhase P M movie A physical (I.biUnion fun p => (raw p).finsetCells)
      S clip upper time height r minimum nativeCount carrierCount oldBound oldClear C mesh,
      FiniteRegionTiling (deleteAxisPalette P movie) F.nativeComplement := by sorry
