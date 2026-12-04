-- Prove2me | solution 1 for ContinuousRectangleTilings.classification
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T15:04:08.034168+00:00
-- url     : https://prove2.me/submissions/52c8d93a-72b2-4fc6-9b8a-d44cce072bab

import Mathlib.Data.Finset.Sort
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Rotate
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Group
import Mathlib.Data.Int.Init
import Mathlib.Data.Fintype.Sigma
import Definitions.hex_2e.hex_8d.Def_RectangleTilingsPreparedPositiveOutwardCap
import Definitions.hex_56.hex_fb.Def_RectangleTilingsPreparedAttachedRightProgram
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue
import Definitions.hex_da.hex_21.Def_RectangleTilingsRestrictedHeldRoomAtlas
import Definitions.hex_46.hex_69.Def_RectangleTilingsOrdinaryBirthAtlas
import Definitions.hex_7b.hex_4d.Def_RectangleTilingsActualDirectionalHeldSolvers
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_ed.hex_dc.Def_RectangleTilingsCausalOrdinaryArrayState
import Definitions.hex_12.hex_b8.Def_RectangleTilingsActualOutsideRightRetiming
import Definitions.hex_ac.hex_45.Def_RectangleTilingsForwardOrdinaryEventExecution
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_bc.hex_4c.Def_RectangleTilingsActualProtectedRunBatches
import Definitions.hex_d8.hex_4b.Def_RectangleTilingsActualBackwardEventChronology
import Definitions.hex_d0.hex_11.Def_RectangleTilingsActualForwardEventChronology
import Definitions.hex_a1.hex_4e.Def_RectangleTilingsPreparedInwardRunPackets
import Definitions.hex_3f.hex_59.Def_RectangleTilingsPreparedActualOutsideHalves
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_fa.hex_82.Def_RectangleTilingsActualFourDimensionalClosure
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_44.hex_51.Def_RectangleTilingsMachineRecodingTiming
import Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_1d.hex_e3.Def_RectangleTilingsUnaryParkedCollectorArrivals
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_7d.hex_f9.Def_RectangleTilingsPreparedRightCapBranches
import Definitions.hex_f5.hex_79.Def_RectangleTilingsActualPreparedRightHalf
import Definitions.hex_2a.hex_a1.Def_RectangleTilingsPreparedAttachedCapRoster
import Definitions.hex_e4.hex_6e.Def_RectangleTilingsArithmetic
import Definitions.hex_c7.hex_b7.Def_RectangleTilingsPadding
import Definitions.hex_ec.hex_ef.Def_RectangleTilingsLayer
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_97.hex_b6.Def_RectangleTilingsTorusGluing
import Definitions.hex_4c.hex_57.Def_RectangleTilingsVolumeObstruction
import Definitions.hex_3f.hex_a6.Def_RectangleTilingsLocalRules
import Definitions.hex_4c.hex_34.Def_RectangleTilingsAdic
import Definitions.hex_fa.hex_c4.Def_RectangleTilingsCommonRoots
import Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility
import Definitions.hex_f6.hex_2d.Def_RectangleTilingsRowComparison
import Definitions.hex_f0.hex_13.Def_RectangleTilingsCyclicReduction
import Definitions.hex_19.hex_11.Def_RectangleTilingsBarPotential
import Definitions.hex_d3.hex_bd.Def_RectangleTilingsStageFactor
import Definitions.hex_db.hex_43.Def_RectangleTilingsPainting
import Definitions.hex_c8.hex_25.Def_RectangleTilingsTorus
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_31.hex_d2.Def_RectangleTilingsRawCapOrdinaryAtlas
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_17.hex_c0.Def_RectangleTilingsPreparedOrdinaryBirth
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_75.hex_70.Def_RectangleTilingsOrdinaryPriorBankStock
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_f5.hex_e4.Def_RectangleTilingsForwardPrefixAtlases
import Definitions.hex_38.hex_10.Def_RectangleTilingsFixedParkingBankAtlas
import Definitions.hex_0a.hex_09.Def_RectangleTilingsEventRunWallAtlas
import Definitions.hex_a3.hex_3c.Def_RectangleTilingsCollectedOrdinaryBirthDriver
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_69.hex_28.Def_RectangleTilingsActualPriorOrdinaryAtlas
import Definitions.hex_43.hex_de.Def_RectangleTilingsPreparedRightCapProgram
import Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_51.hex_74.Def_RectangleTilingsUniformParkedCollectorCenterBudget
import Definitions.hex_14.hex_46.Def_RectangleTilingsUniformMiddleCollectorNumerics
import Definitions.hex_99.hex_30.Def_RectangleTilingsPreparedStandaloneRightProgram
import Definitions.hex_3b.hex_1b.Def_RectangleTilingsGroupedPhaseBudgets
import Definitions.hex_a9.hex_62.Def_RectangleTilingsAttachedCapFirstTiming
import Definitions.hex_67.hex_3a.Def_RectangleTilingsActualStandaloneCapPrefix
import Definitions.hex_07.hex_77.Def_RectangleTilingsActualPreparedStandaloneCap
import Definitions.hex_22.hex_d9.Def_RectangleTilingsScheduledOutsideArrayBalance
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_3c.hex_60.Def_RectangleTilingsCausalOutsideBankCertificate
import Definitions.hex_84.hex_a1.Def_RectangleTilingsActualConstructedCollectorPhase
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_89.hex_ab.Def_RectangleTilingsActualMachineStartupScalars
import Definitions.hex_10.hex_27.Def_RectangleTilingsActualMachineScheduleScalars
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_19.hex_77.Def_RectangleTilingsActualOrdinaryBirthDriver
import Definitions.hex_3e.hex_74.Def_RectangleTilingsActualMovieBank
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_57.hex_8b.Def_RectangleTilingsRealizedMovieRoomBank
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_45.hex_43.Def_RectangleTilingsScheduledMovieRestore
import Definitions.hex_55.hex_e9.Def_RectangleTilingsRealizedRunSourceBatches
import Definitions.hex_f8.hex_63.Def_RectangleTilingsActualRightOutsideData
import Definitions.hex_2a.hex_2a.Def_RectangleTilingsActualOutsideMachineData
import Definitions.hex_b0.hex_f6.Def_RectangleTilingsActualLeftOutsideData
import Definitions.hex_92.hex_91.Def_RectangleTilingsActualBilateralOutsideData
import Definitions.hex_e1.hex_0a.Def_RectangleTilingsPreparedForwardOrdinary
import Definitions.hex_70.hex_e8.Def_RectangleTilingsActualOutsideStock
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_c3.hex_8c.Def_RectangleTilingsRunCollectorOrientation
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_78.hex_ea.Def_RectangleTilingsActualProtectedRunReadback
import Definitions.hex_00.hex_45.Def_RectangleTilingsActualInitialOutsideCut
import Definitions.hex_ad.hex_2a.Def_RectangleTilingsUpperCapParkingReadback
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_d9.hex_22.Def_RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Theorems.hex_57.hex_6b.Thm_ContinuousRectangleTilings_BarCocycle_noContinuousPlanarBars
import Theorems.hex_dd.hex_59.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_positiveAttachedOutwardCap
import Theorems.hex_69.hex_24.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_attachedCapProgramBuilder_of_wideEmission
import Theorems.hex_9b.hex_15.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_producesRight_of_backwardOrdinaryCells
import Theorems.hex_3e.hex_0f.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_standaloneCap
import Theorems.hex_5b.hex_0f.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_capEmission
import Theorems.hex_12.hex_72.Thm_ContinuousRectangleTilings_ScheduledDirectionalMovie_exists_backwardEventChronology
import Theorems.hex_90.hex_da.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_backwardOrdinaryCellBuilder_of_actualStock
import Theorems.hex_9b.hex_97.Thm_ContinuousRectangleTilings_hasContinuousTiling_four_of_uniformDirectionalFiller
import Theorems.hex_99.hex_a0.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_producesLeft_of_forwardOrdinaryCells
import Theorems.hex_79.hex_75.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_forwardOrdinaryCellBuilder_four
import Theorems.hex_97.hex_cc.Thm_ContinuousRectangleTilings_ActualMovieMachinePlan_finish_from_actualOutside
import Theorems.hex_db.hex_3e.Thm_ContinuousRectangleTilings_ActualDirectionalMovieStartup_choose_actualPlan
import Theorems.hex_a4.hex_36.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_positiveHeldRoomAtlas_three
import Theorems.hex_6f.hex_7c.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_actualDirectionalMovieStartup_withPrerequisites_four
import Theorems.hex_70.hex_e6.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_actualCapHeldAtlas_four
import Theorems.hex_9e.hex_23.Thm_ContinuousRectangleTilings_ScheduledMovieRealization_UpperCapLookahead_machineOutput_of_positiveOutward

/-!
# The q-adic parity configuration

The arithmetic construction used for a compact free orbit closure. The base
`q` need not be prime. The depth of a nonzero lattice point is the first
positive exponent for which it leaves the coordinatewise divisibility kernel.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings









theorem AdicDivisible.mono {d q k l : ℕ} {u : Site d}
    (hu : AdicDivisible q k u) (hlk : l ≤ k) : AdicDivisible q l u := by
  intro i
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow q hlk)).trans (hu i)

theorem AdicDivisible.add {d q k : ℕ} {u v : Site d}
    (hu : AdicDivisible q k u) (hv : AdicDivisible q k v) :
    AdicDivisible q k (u + v) := fun i => dvd_add (hu i) (hv i)

theorem AdicDivisible.sub {d q k : ℕ} {u v : Site d}
    (hu : AdicDivisible q k u) (hv : AdicDivisible q k v) :
    AdicDivisible q k (u - v) := fun i => dvd_sub (hu i) (hv i)



theorem adicDivisible_add_iff {d q k : ℕ} {u v : Site d}
    (hv : AdicDivisible q k v) :
    AdicDivisible q k (u + v) ↔ AdicDivisible q k u := by
  constructor
  · intro h
    have hs := h.sub hv
    simpa only [add_sub_cancel_right] using hs
  · exact fun h => h.add hv













theorem adicDepth_le_of_exit {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u : Site d} {k : ℕ} (hexit : ¬ AdicDivisible q k u) : adicDepth q hq u ≤ k := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hexit (adicDivisible_zero q k)
  simpa only [adicDepth, dif_neg hu] using Nat.find_min' (exists_adic_exit q hq hu) hexit



/-- Outside the `q^k` kernel, translation by a member of that kernel preserves
the entire first-exit depth, and therefore preserves its parity. -/
theorem adicDepth_add_of_divisible {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u v : Site d} {k : ℕ} (hu : ¬ AdicDivisible q k u)
    (hv : AdicDivisible q k v) : adicDepth q hq (u + v) = adicDepth q hq u := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (adicDivisible_zero q k)
  have hle := adicDepth_le_of_exit q hq hu
  apply adicDepth_eq_of_first_exit q hq
  · intro h
    exact adicDepth_exit q hq hu0 ((adicDivisible_add_iff (hv.mono hle)).mp h)
  · intro l hl
    exact (adicDepth_divisible_before q hq hl).add (hv.mono (Nat.le_trans hl.le hle))

theorem adicDepth_sub_of_divisible {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u v : Site d} {k : ℕ} (hu : ¬ AdicDivisible q k u)
    (hv : AdicDivisible q k v) : adicDepth q hq (u - v) = adicDepth q hq u := by
  simpa only [sub_eq_add_neg] using
    adicDepth_add_of_divisible q hq hu ((adicDivisible_neg_iff q k v).mpr hv)





theorem adicParity_succ_ne (k : ℕ) : adicParity (k + 1) ≠ adicParity k := by
  have hlt : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hcases with h | h <;> simp [adicParity, Nat.add_mod, h]







theorem adicConfiguration_sub_of_divisible {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u v : Site d} {k : ℕ} (hu : ¬ AdicDivisible q k u)
    (hv : AdicDivisible q k v) : adicConfiguration q hq (u - v) = adicConfiguration q hq u := by
  simp only [adicConfiguration, adicDepth_sub_of_divisible q hq hu hv]



theorem adicDivisible_point {d : ℕ} (q k : ℕ) (i : Fin d) :
    AdicDivisible q k (adicPoint q k i) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp [adicPoint]
  · simp [adicPoint, hj]

theorem not_adicDivisible_point_succ {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (k : ℕ) (i : Fin d) : ¬ AdicDivisible q (k + 1) (adicPoint q k i) := by
  intro h
  have hcast : ((q ^ (k + 1) : ℕ) : ℤ) ∣ ((q ^ k : ℕ) : ℤ) := by
    simpa only [adicPoint, Pi.single_eq_same] using h i
  have hdiv : q ^ (k + 1) ∣ q ^ k := Int.natCast_dvd_natCast.mp hcast
  have hpos : 0 < q ^ k := pow_pos (by omega : 0 < q) k
  have hle : q ^ (k + 1) ≤ q ^ k := Nat.le_of_dvd hpos hdiv
  have hlt : q ^ k < q ^ (k + 1) := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega)
  exact (not_le_of_gt hlt) hle

theorem adicDepth_point {d : ℕ} (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (i : Fin d) :
    adicDepth q hq (adicPoint q k i) = k + 1 := by
  apply adicDepth_eq_of_first_exit q hq (not_adicDivisible_point_succ q hq k i)
  intro l hl
  exact (adicDivisible_point q k i).mono (by omega)

/-- A residue class one level deeper than a nonzero shift distinguishes its
parity from the parity after subtracting that shift. -/
theorem adicConfiguration_sub_ne_of_congruent_point {d : ℕ}
    (q : ℕ) (hq : 2 ≤ q) {g u : Site d} (hg : g ≠ 0) (i : Fin d)
    (hcong : AdicDivisible q (adicDepth q hq g + 1)
      (u - adicPoint q (adicDepth q hq g) i)) :
    adicConfiguration q hq (u - g) ≠ adicConfiguration q hq u := by
  let r := adicDepth q hq g
  let a := adicPoint q r i
  have ha : ¬ AdicDivisible q (r + 1) a := not_adicDivisible_point_succ q hq r i
  have hcong' : AdicDivisible q (r + 1) (u - a) := hcong
  have hdepth_u : adicDepth q hq u = r + 1 := by
    have h := adicDepth_add_of_divisible q hq ha hcong'
    have heq : a + (u - a) = u := by abel
    rw [heq] at h
    exact h.trans (adicDepth_point q hq r i)
  have hu : AdicDivisible q r u := by
    have h := (hcong'.mono (Nat.le_succ r)).add (adicDivisible_point q r i)
    change AdicDivisible q r ((u - a) + a) at h
    have heq : (u - a) + a = u := by abel
    simpa only [heq] using h
  have hgneg : ¬ AdicDivisible q r (-g) := by
    simpa only [adicDivisible_neg_iff] using adicDepth_exit q hq hg
  have hdepth_sub : adicDepth q hq (u - g) = r := by
    calc
      adicDepth q hq (u - g) = adicDepth q hq (-g + u) := by congr 1; abel
      _ = adicDepth q hq (-g) := adicDepth_add_of_divisible q hq hgneg hu
      _ = r := adicDepth_neg q hq g
  change adicParity (adicDepth q hq (u - g)) ≠ adicParity (adicDepth q hq u)
  rw [hdepth_sub, hdepth_u]
  exact (adicParity_succ_ne r).symm

/-- One finite cube contains representatives of every coordinatewise residue
class modulo any positive integer. -/
theorem exists_finite_residue_representatives (d m : ℕ) (hm : 0 < m) :
    ∃ W : Finset (Site d), ∀ z : Site d, ∃ w ∈ W, ∀ i,
      (m : ℤ) ∣ w i - z i := by
  classical
  let embed : (Fin d → Fin m) → Site d := fun w i => ((w i).val : ℤ)
  refine ⟨Finset.univ.image embed, ?_⟩
  intro z
  have hres (i : Fin d) : ∃ n : ℕ, (n : ℤ) < (m : ℤ) ∧
      Int.ModEq (m : ℤ) (n : ℤ) (z i) :=
    Int.existsUnique_equiv_nat (z i) (by exact_mod_cast hm)
  choose n hn hmod using hres
  let w : Fin d → Fin m := fun i => ⟨n i, by exact_mod_cast hn i⟩
  refine ⟨embed w, Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, ?_⟩
  intro i
  exact Int.modEq_iff_dvd.mp (hmod i).symm

/-- Every nonzero shift is separated from every translate of the q-adic
configuration by a common finite set of coordinates. -/
theorem adicConfiguration_finite_separation {d : ℕ} (q : ℕ) (hq : 2 ≤ q) :
    ∀ g : Site d, g ≠ 0 → ∃ W : Finset (Site d), ∀ t : Site d,
      ∃ w ∈ W, shift t (adicConfiguration q hq) (w - g) ≠
        shift t (adicConfiguration q hq) w := by
  intro g hg
  obtain ⟨i, _⟩ := Function.ne_iff.mp hg
  let r := adicDepth q hq g
  let a := adicPoint q r i
  let m := q ^ (r + 1)
  obtain ⟨W, hW⟩ := exists_finite_residue_representatives d m
    (pow_pos (by omega : 0 < q) _)
  refine ⟨W, ?_⟩
  intro t
  obtain ⟨w, hw, hwres⟩ := hW (t + a)
  have hcong : AdicDivisible q (r + 1) ((w - t) - a) := by
    intro j
    simpa only [m, Pi.add_apply, Pi.sub_apply, sub_sub] using hwres j
  have hdiff := adicConfiguration_sub_ne_of_congruent_point q hq hg i hcong
  refine ⟨w, hw, ?_⟩
  change adicConfiguration q hq ((w - g) - t) ≠ adicConfiguration q hq (w - t)
  have heq : (w - g) - t = (w - t) - g := by abel
  rw [heq]
  exact hdiff

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- On a compact space of configurations, a continuous map into a discrete space
    is determined by a single finite set of input coordinates. -/
theorem exists_finite_coordinates_of_compact
    {I A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] {K : Set (I → A)}
    (hK : IsCompact K) (f : K → B) (hf : Continuous f) :
    ∃ W : Finset I, ∀ a b : K, (∀ i ∈ W, a.val i = b.val i) → f a = f b := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (K × K) := {x | f x.1 ≠ f x.2}
  let U (i : I) : Set (K × K) := {x | x.1.val i ≠ x.2.val i}
  have hS : IsCompact S := by
    have hc : Continuous (fun x : K × K => (f x.1, f x.2)) :=
      (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
    exact ((isClosed_discrete {z : B × B | z.1 ≠ z.2}).preimage hc).isCompact
  have hU (i : I) : IsOpen (U i) := by
    have hcoord : Continuous (fun a : K => a.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hc : Continuous (fun x : K × K => (x.1.val i, x.2.val i)) :=
      (hcoord.comp continuous_fst).prodMk (hcoord.comp continuous_snd)
    exact (isOpen_discrete {z : A × A | z.1 ≠ z.2}).preimage hc
  have hcover : S ⊆ ⋃ i, U i := by
    intro x hx
    by_contra hx'
    have hxeq : x.1 = x.2 := by
      apply Subtype.ext
      funext i
      by_contra h
      exact hx' (Set.mem_iUnion.mpr ⟨i, h⟩)
    exact hx (congrArg f hxeq)
  obtain ⟨W, hW⟩ := hS.elim_finite_subcover U hU hcover
  refine ⟨W, ?_⟩
  intro a b hcoords
  by_contra hfne
  obtain ⟨i, hi, hab⟩ := Set.mem_iUnion₂.mp (hW (show (a, b) ∈ S from hfne))
  exact hab (hcoords i hi)



theorem isCompact_binaryOrbitClosure {d : ℕ} (x : Site d → Bool) :
    IsCompact (binaryOrbitClosure x) :=
  isClosed_closure.isCompact

/-- A neighborhood of coordinates that distinguishes every translate from its
    g-shift also distinguishes each member of the orbit closure. -/
theorem binaryOrbitClosure_subset_free_of_finite_separation {d : ℕ}
    (x : Site d → Bool)
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ W : Finset (Site d),
      ∀ t : Site d, ∃ w ∈ W, shift t x (w - g) ≠ shift t x w) :
    binaryOrbitClosure x ⊆ {y | IsFree y} := by
  intro y hy g hg
  by_contra hne
  obtain ⟨W, hW⟩ := hsep g hne
  let U (w : Site d) : Set (Site d → Bool) := {z | z (w - g) ≠ z w}
  have hclosed (w : Site d) : IsClosed (U w) := by
    have hc : Continuous (fun z : Site d → Bool => (z (w - g), z w)) :=
      (continuous_apply (w - g)).prodMk (continuous_apply w)
    exact (isClosed_discrete {uv : Bool × Bool | uv.1 ≠ uv.2}).preimage hc
  have hsubset : Set.range (fun t : Site d => shift t x) ⊆ ⋃ w ∈ W, U w := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨w, hw, hne⟩ := hW t
    exact Set.mem_iUnion₂.mpr ⟨w, hw, hne⟩
  have hy' := closure_minimal hsubset (isClosed_biUnion_finset (fun w _ => hclosed w)) hy
  obtain ⟨w, _, hw⟩ := Set.mem_iUnion₂.mp hy'
  exact hw (congrFun hg w)

/-- The compact orbit-closure hypothesis gives a uniform finite local rule for the
    output at the origin, as required in the finite-torus construction. -/
theorem origin_label_finitely_determined_on_orbitClosure {d : ℕ}
    {P : Finset (Box d)} (x : Site d → Bool)
    (hfree : binaryOrbitClosure x ⊆ {y | IsFree y})
    (f : FreeBinaryShift d → TilingSpace P) (hf : Continuous f) :
    ∃ W : Finset (Site d), ∀ a b : binaryOrbitClosure x,
      (∀ w ∈ W, a.val w = b.val w) →
      (f ⟨a.val, hfree a.property⟩).val 0 = (f ⟨b.val, hfree b.property⟩).val 0 := by
  have incl : Continuous (fun a : binaryOrbitClosure x =>
      (⟨a.val, hfree a.property⟩ : FreeBinaryShift d)) :=
    continuous_subtype_val.subtype_mk _
  have hLabel : Continuous (fun y : FreeBinaryShift d => (f y).val 0) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp hf)
  exact exists_finite_coordinates_of_compact (isCompact_binaryOrbitClosure x)
    (fun a => (f ⟨a.val, hfree a.property⟩).val 0) (hLabel.comp incl)

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings



namespace TileRefinement

variable {d : ℕ} {P Q : Finset (Box d)} (f : TileRefinement P Q)



theorem continuous_mapTiling : Continuous f.mapTiling := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro u
  have hlabel : Continuous f.label := continuous_of_discreteTopology
  have hval : Continuous (Subtype.val : TilingSpace P → Site d → TileLabel P) :=
    continuous_subtype_val
  exact hlabel.comp ((continuous_apply u).comp hval)

theorem mapTiling_equivariant (g : Site d) (x : TilingSpace P) :
    f.mapTiling (shiftTiling g x) = shiftTiling g (f.mapTiling x) := by
  apply Subtype.ext
  rfl

theorem hasContinuousTiling (f : TileRefinement P Q)
    (h : HasContinuousTiling P) : HasContinuousTiling Q := by
  obtain ⟨g, hg, hequiv⟩ := h
  refine ⟨f.mapTiling ∘ g, f.continuous_mapTiling.comp hg, ?_⟩
  intro t x
  change f.mapTiling (g (shiftFree t x)) = shiftTiling t (f.mapTiling (g x))
  rw [hequiv, f.mapTiling_equivariant]

end TileRefinement





















/-- Failure of the two-axis condition yields a continuous tiling by two orthogonal bars. -/
theorem orthogonalBars_of_not_twoAxisCondition {d : ℕ} {P : Finset (Box d)}
    (h : HasContinuousTiling P) (hP : ¬ TwoAxisCondition P) :
    ∃ (i j : Fin d) (p q : ℕ+), i ≠ j ∧ Nat.Prime (p : ℕ) ∧ Nat.Prime (q : ℕ) ∧
      HasContinuousTiling ({axisBar i p, axisBar j q} : Finset (Box d)) := by
  classical
  unfold TwoAxisCondition at hP
  push Not at hP
  obtain ⟨i, j, hij, p, q, hp, hq, hb⟩ := hP
  let p' : ℕ+ := ⟨p, hp.pos⟩
  let q' : ℕ+ := ⟨q, hq.pos⟩
  let Q : Finset (Box d) := {axisBar i p', axisBar j q'}
  let axis (R : ↥P) : Fin d := if p ∣ (R.val i : ℕ) then i else j
  let len (R : ↥P) : ℕ+ := if p ∣ (R.val i : ℕ) then p' else q'
  have hQ (R : ↥P) : axisBar (axis R) (len R) ∈ Q := by
    by_cases hR : p ∣ (R.val i : ℕ) <;> simp [axis, len, hR, Q]
  have hdiv (R : ↥P) : (len R : ℕ) ∣ (R.val (axis R) : ℕ) := by
    by_cases hR : p ∣ (R.val i : ℕ)
    · simp [axis, len, hR, p']
    · have hj := hb R.val R.property hR
      simpa [axis, len, hR, q'] using hj
  exact ⟨i, j, p', q', hij, hp, hq, (barRefinement axis len hQ hdiv).hasContinuousTiling h⟩

end ContinuousRectangleTilings

/-!
# The finite arithmetic test for a rectangle palette

These lemmas formalize manuscript lines 58--63. Volume gcd one forces gcd
one on each individual axis. Consequently the two-axis condition need only
be checked at primes occurring among the finitely many side lengths.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators



theorem axis_gcd_dvd_volume_gcd {d : ℕ} (palette : Finset (Box d)) (i : Fin d) :
    palette.gcd (fun R => (R i : ℕ)) ∣ palette.gcd volume := by
  apply Finset.dvd_gcd
  intro R hR
  exact (Finset.gcd_dvd hR).trans (side_dvd_volume R i)

theorem VolumeGCDOne.axis_gcd_eq_one {d : ℕ} {palette : Finset (Box d)}
    (hV : VolumeGCDOne palette) (i : Fin d) :
    palette.gcd (fun R => (R i : ℕ)) = 1 := by
  apply Nat.dvd_one.mp
  have h := axis_gcd_dvd_volume_gcd palette i
  rw [show palette.gcd volume = 1 from hV] at h
  exact h

theorem VolumeGCDOne.exists_axis_not_dvd {d : ℕ} {palette : Finset (Box d)}
    (hV : VolumeGCDOne palette) (i : Fin d) {p : ℕ} (hp : Nat.Prime p) :
    ∃ R ∈ palette, ¬ p ∣ (R i : ℕ) := by
  classical
  by_contra h
  have hall : ∀ R ∈ palette, p ∣ (R i : ℕ) := by
    intro R hR
    by_contra hRnot
    exact h ⟨R, hR, hRnot⟩
  have hdiv : p ∣ palette.gcd (fun R => (R i : ℕ)) := Finset.dvd_gcd hall
  rw [hV.axis_gcd_eq_one i] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)













end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings



























theorem continuous_layerFree {r k : ℕ} (hr : 0 < r) :
    Continuous (layerFree (k := k) hr) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro z
  by_cases hz : rightSite z = 0
  · simpa [layerFree, layerExtension, hz] using
      (continuous_apply (leftSite z)).comp
        (continuous_subtype_val : Continuous (Subtype.val : FreeBinaryShift r → Site r → Bool))
  · simpa [layerFree, layerExtension, hz] using
      (continuous_const : Continuous (fun _ : FreeBinaryShift r => false))

theorem layerFree_equivariant {r k : ℕ} (hr : 0 < r)
    (g : Site r) (x : FreeBinaryShift r) :
    layerFree (k := k) hr (shiftFree g x) = shiftFree (layerSite g) (layerFree hr x) := by
  apply Subtype.ext
  funext z
  change layerExtension (shift g x.val) z = layerExtension x.val (z - layerSite g)
  simp [layerExtension, shift]





























theorem continuous_restrictTiling {r k : ℕ} {P : Finset (Box r)} :
    Continuous (restrictTiling (r := r) (k := k) (P := P)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro u
  have hlabel : Continuous (restrictLabel (r := r) (k := k) (P := P)) :=
    continuous_of_discreteTopology
  have hval : Continuous
      (Subtype.val : TilingSpace (padPalette P k) → Site (r + k) → TileLabel (padPalette P k)) :=
    continuous_subtype_val
  exact hlabel.comp ((continuous_apply (layerSite (k := k) u)).comp hval)

theorem restrictTiling_equivariant {r k : ℕ} {P : Finset (Box r)}
    (g : Site r) (x : TilingSpace (padPalette P k)) :
    restrictTiling (shiftTiling (layerSite g) x) = shiftTiling g (restrictTiling x) := by
  apply Subtype.ext
  funext u
  change restrictLabel (x.val (layerSite u - layerSite g)) =
    restrictLabel (x.val (layerSite (u - g)))
  have h : layerSite (k := k) u - layerSite g = layerSite (u - g) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [layerSite]
  rw [h]

/-- Restriction to a coordinate layer, as in the classification manuscript. -/
theorem hasContinuousTiling_of_padPalette {r k : ℕ} (hr : 0 < r) {P : Finset (Box r)}
    (h : HasContinuousTiling (padPalette P k)) : HasContinuousTiling P := by
  obtain ⟨f, hcontinuous, hequiv⟩ := h
  refine ⟨fun x => restrictTiling (f (layerFree hr x)),
    continuous_restrictTiling.comp (hcontinuous.comp (continuous_layerFree hr)), ?_⟩
  intro g x
  change restrictTiling (f (layerFree hr (shiftFree g x))) =
    shiftTiling g (restrictTiling (f (layerFree hr x)))
  rw [layerFree_equivariant, hequiv, restrictTiling_equivariant]

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings













/-- Adding unit sides preserves the two-axis criterion under the volume condition. -/
theorem TwoAxisCondition.padPalette {r : ℕ} {P : Finset (Box r)}
    (hP : TwoAxisCondition P) (hne : P.Nonempty) (hV : VolumeGCDOne P) (k : ℕ) :
    TwoAxisCondition (ContinuousRectangleTilings.padPalette P k) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij p q hp hq
      have hdiff : i ≠ j := fun h => hij (congrArg (Fin.castAdd k) h)
      obtain ⟨R, hR, hip, hjq⟩ := hP i j hdiff p q hp hq
      exact ⟨padBox R, mem_padPalette_of_mem hR k, by simpa using hip,
        by simpa using hjq⟩
    · intro _ p q hp hq
      obtain ⟨R, hR, hip⟩ := hV.exists_axis_not_dvd i hp
      exact ⟨padBox R, mem_padPalette_of_mem hR k, by simpa using hip,
        by simpa using hq.not_dvd_one⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro _ p q hp hq
      obtain ⟨R, hR, hjq⟩ := hV.exists_axis_not_dvd j hq
      exact ⟨padBox R, mem_padPalette_of_mem hR k, by simpa using hp.not_dvd_one,
        by simpa using hjq⟩
    · intro _ p q hp hq
      obtain ⟨R, hR⟩ := hne
      exact ⟨padBox R, mem_padPalette_of_mem hR k, by simpa using hp.not_dvd_one,
        by simpa using hq.not_dvd_one⟩

/-- The sufficient direction in dimension four implies it throughout dimensions one to four. -/
theorem sufficient_through_four_of_four
    (hfour : ∀ P : Finset (Box 4),
      P.Nonempty → VolumeGCDOne P → TwoAxisCondition P → HasContinuousTiling P)
    {d : ℕ} (hd : 1 ≤ d) (hd4 : d ≤ 4) {P : Finset (Box d)} (hne : P.Nonempty)
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P) : HasContinuousTiling P := by
  have href (n : ℕ) (hn : n = 4) : ∀ Q : Finset (Box n),
      Q.Nonempty → VolumeGCDOne Q → TwoAxisCondition Q → HasContinuousTiling Q := by
    subst n
    exact hfour
  have hdim : d + (4 - d) = 4 := Nat.add_sub_of_le hd4
  apply hasContinuousTiling_of_padPalette (k := 4 - d) hd
  exact href _ hdim (padPalette P (4 - d)) (padPalette_nonempty.mpr hne)
    (volumeGCDOne_padPalette.mpr hV) (hP.padPalette hne hV _)

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {m n : ℕ}























theorem continuous_reindexFree (e : Fin m ≃ Fin n) : Continuous (reindexFree e) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro u
  exact (continuous_apply (reindexSite e u)).comp
    (continuous_subtype_val : Continuous (Subtype.val : FreeBinaryShift m → Site m → Bool))

theorem reindexFree_equivariant (e : Fin m ≃ Fin n)
    (g : Site m) (x : FreeBinaryShift m) :
    reindexFree e (shiftFree g x) =
      shiftFree ((reindexSite e).symm g) (reindexFree e x) := by
  apply Subtype.ext
  funext u
  change x.val (reindexSite e u - g) =
    x.val (reindexSite e (u - (reindexSite e).symm g))
  rw [map_sub, AddEquiv.apply_symm_apply]



theorem continuous_reindexTiling (e : Fin m ≃ Fin n) {P : Finset (Box n)} :
    Continuous (reindexTiling e (P := P)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro u
  have hlabel : Continuous (reindexLabel e (P := P)) := continuous_of_discreteTopology
  have hval : Continuous (Subtype.val : TilingSpace P → Site n → TileLabel P) :=
    continuous_subtype_val
  exact hlabel.comp ((continuous_apply ((reindexSite e).symm u)).comp hval)

theorem reindexTiling_equivariant (e : Fin m ≃ Fin n) {P : Finset (Box n)}
    (g : Site n) (x : TilingSpace P) :
    reindexTiling e (shiftTiling g x) =
      shiftTiling (reindexSite e g) (reindexTiling e x) := by
  apply Subtype.ext
  funext u
  change reindexLabel e (x.val ((reindexSite e).symm u - g)) =
    reindexLabel e (x.val ((reindexSite e).symm (u - reindexSite e g)))
  rw [map_sub, AddEquiv.symm_apply_apply]

/-- Continuous tileability is invariant under any permutation of coordinates. -/
theorem hasContinuousTiling_reindex (e : Fin m ≃ Fin n) {P : Finset (Box n)}
    (h : HasContinuousTiling P) : HasContinuousTiling (reindexPalette e P) := by
  obtain ⟨f, hf, hequiv⟩ := h
  refine ⟨fun x => reindexTiling e (f (reindexFree e x)),
    (continuous_reindexTiling e).comp (hf.comp (continuous_reindexFree e)), ?_⟩
  intro g x
  change reindexTiling e (f (reindexFree e (shiftFree g x))) =
    shiftTiling g (reindexTiling e (f (reindexFree e x)))
  rw [reindexFree_equivariant, hequiv, reindexTiling_equivariant,
    AddEquiv.apply_symm_apply]





/-- Any two distinct coordinate directions can be moved to the first two axes. -/
theorem exists_two_axis_reindex {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    ∃ e : Fin (2 + (d - 2)) ≃ Fin d,
      e ((0 : Fin 2).castAdd (d - 2)) = i ∧
      e ((1 : Fin 2).castAdd (d - 2)) = j := by
  classical
  have hd : 2 ≤ d := by
    by_contra h
    have hi : i.val = 0 := by omega
    have hj : j.val = 0 := by omega
    exact hij (Fin.ext (hi.trans hj.symm))
  let f : Fin 2 → Fin d := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hd⟩
  let g : Fin 2 → Fin d := ![i, j]
  have hf : Function.Injective f := by
    intro a b h
    exact Fin.ext (congrArg (fun z : Fin d => z.val) h)
  have hg : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have hdim : 2 + (d - 2) = d := by omega
  let e : Fin (2 + (d - 2)) ≃ Fin d := (finCongr hdim).trans σ
  refine ⟨e, ?_, ?_⟩
  · change σ ((finCongr hdim) ((0 : Fin 2).castAdd (d - 2))) = i
    have hc : (finCongr hdim) ((0 : Fin 2).castAdd (d - 2)) = f 0 := by
      apply Fin.ext
      rfl
    rw [hc]
    exact hσ 0
  · change σ ((finCongr hdim) ((1 : Fin 2).castAdd (d - 2))) = j
    have hc : (finCongr hdim) ((1 : Fin 2).castAdd (d - 2)) = f 1 := by
      apply Fin.ext
      rfl
    rw [hc]
    exact hσ 1

/-- Reindexing and restriction to the zero layer turn a continuous tiling by
two arbitrary orthogonal bars into one by the two standard planar bars. -/
theorem hasContinuousPlanarBars_of_orthogonalBars {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (p q : ℕ+)
    (h : HasContinuousTiling ({axisBar i p, axisBar j q} : Finset (Box d))) :
    HasContinuousTiling ({axisBar (0 : Fin 2) p, axisBar (1 : Fin 2) q} : Finset (Box 2)) := by
  classical
  obtain ⟨e, he0, he1⟩ := exists_two_axis_reindex i j hij
  have hi : e.symm i = (0 : Fin 2).castAdd (d - 2) := by
    simpa only [Equiv.symm_apply_apply] using (congrArg e.symm he0).symm
  have hj : e.symm j = (1 : Fin 2).castAdd (d - 2) := by
    simpa only [Equiv.symm_apply_apply] using (congrArg e.symm he1).symm
  have hP :
      reindexPalette e ({axisBar i p, axisBar j q} : Finset (Box d)) =
        padPalette ({axisBar (0 : Fin 2) p, axisBar (1 : Fin 2) q} : Finset (Box 2)) (d - 2) := by
    simp [reindexPalette, padPalette, reindexBoxEmbedding, padBoxEmbedding, hi, hj]
  have h' := hasContinuousTiling_reindex e h
  rw [hP] at h'
  exact hasContinuousTiling_of_padPalette (by decide : 0 < 2) h'

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings





theorem torusRepresentative_bounds {d m : ℕ} [NeZero m] (u : TorusSite d m)
    (i : Fin d) : 0 ≤ torusRepresentative u i ∧ torusRepresentative u i < (m : ℤ) := by
  change 0 ≤ ((u i).val : ℤ) ∧ ((u i).val : ℤ) < (m : ℤ)
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt (u i))⟩



/-- Reducing one box with an agreeing collar modulo the period produces a
    consistent torus labeling. -/
theorem torusTiling_of_collar_agreement {d m L : ℕ} [NeZero m]
    {P : Finset (Box d)} (x : Site d → TileLabel P) (hx : IsTiling x)
    (hL : ∀ R ∈ P, ∀ i, (R i : ℕ) ≤ L)
    (hagree : ∀ u, InTorusCollar m L u →
      x (torusRepresentative (torusQuotient d m u)) = x u) :
    IsTorusTiling (x ∘ torusRepresentative : TorusSite d m → TileLabel P) := by
  intro u v
  let a := torusRepresentative u
  let b := a - offsetVector (x a).offset + offsetVector v
  let w := u - torusOffsetVector (x a).offset + torusOffsetVector v
  have hw : torusQuotient d m b = w := by simp [b, a, w]
  have hb : InTorusCollar m L b := by
    intro i
    obtain ⟨ha₁, ha₂⟩ := torusRepresentative_bounds u i
    have hsize := hL (x a).tile.val (x a).tile.property i
    have ho := ((x a).offset i).isLt
    have hv := (v i).isLt
    change -(L : ℤ) ≤ a i - ((x a).offset i).val + (v i).val ∧
      a i - ((x a).offset i).val + (v i).val < (m : ℤ) + (L : ℤ)
    change 0 ≤ a i at ha₁
    change a i < (m : ℤ) at ha₂
    change (v i).val < ((x a).tile.val i : ℕ) at hv
    omega
  change x (torusRepresentative w) = ⟨(x a).tile, v⟩
  rw [← hw, hagree b hb]
  exact hx a v

/-- Reduction followed by taking the representative is the identity inside the period box. -/
theorem torusRepresentative_torusQuotient_of_bounds {d m : ℕ} [NeZero m]
    (u : Site d) (hu : ∀ i, 0 ≤ u i ∧ u i < (m : ℤ)) :
    torusRepresentative (torusQuotient d m u) = u := by
  funext i
  have hcast : ((u i).toNat : ℤ) = u i := Int.toNat_of_nonneg (hu i).1
  have hlt : (u i).toNat < m := by have h := (hu i).2; omega
  change (((u i : ZMod m).val : ℕ) : ℤ) = u i
  calc
    _ = ((u i).toNat : ℤ) := by
      congr 1
      have h : (u i : ZMod m) = ((u i).toNat : ZMod m) := by
        rw [← Int.cast_natCast, hcast]
      rw [h, ZMod.val_natCast_of_lt hlt]
    _ = _ := hcast

private theorem intCast_ne_zero_of_between {m : ℕ} {x : ℤ}
    (hx₁ : 0 < x) (hx₂ : x < (m : ℤ)) : (x : ZMod m) ≠ 0 := by
  intro hx
  have h := (ZMod.intCast_eq_intCast_iff' x 0 m).mp (by simpa using hx)
  rw [Int.zero_emod, Int.emod_eq_of_lt hx₁.le hx₂] at h
  omega

/-- A finite-window rule applied to a configuration periodic away from the zero
    residue class yields a valid torus labeling once the period fits a collar
    disjoint from all exceptional positions read by the rule. -/
theorem exists_torusTiling_of_finite_rule {d m L B : ℕ} [NeZero m]
    {P : Finset (Box d)} (x : Site d → Bool) (y : Site d → TileLabel P)
    (hy : IsTiling y) (hL : ∀ R ∈ P, ∀ i, (R i : ℕ) ≤ L)
    (W : Finset (Site d)) (hW : ∀ w ∈ W, ∀ i, -(B : ℤ) ≤ w i ∧ w i ≤ (B : ℤ))
    (hm : 2 * (L + B + 1) < m)
    (hrule : ∀ u v, (∀ w ∈ W, x (w + u) = x (w + v)) → y u = y v)
    (hperiod : ∀ a b, torusQuotient d m a = torusQuotient d m b →
      torusQuotient d m a ≠ 0 → x a = x b) :
    ∃ z : TorusSite d m → TileLabel P, IsTorusTiling z := by
  let c : Site d := fun _ => (L : ℤ) + B + 1
  let y' := shift (-c) y
  have hy' : IsTiling y' := (shiftTiling (-c) ⟨y, hy⟩).property
  refine ⟨y' ∘ torusRepresentative, torusTiling_of_collar_agreement y' hy' hL ?_⟩
  intro u hu
  let v := torusRepresentative (torusQuotient d m u)
  by_cases hbounds : ∀ i, 0 ≤ u i ∧ u i < (m : ℤ)
  · exact congrArg y' (torusRepresentative_torusQuotient_of_bounds u hbounds)
  push Not at hbounds
  obtain ⟨i, hi⟩ := hbounds
  obtain ⟨hu₁, hu₂⟩ := hu i
  have hm' : 2 * ((L : ℤ) + B + 1) < (m : ℤ) := by exact_mod_cast hm
  have he : torusQuotient d m v = torusQuotient d m u := by simp [v]
  change y (v - -c) = y (u - -c)
  rw [sub_neg_eq_add, sub_neg_eq_add]
  apply Eq.symm
  apply hrule
  intro w hw
  obtain ⟨hw₁, hw₂⟩ := hW w hw i
  have hsame : torusQuotient d m (w + (u + c)) = torusQuotient d m (w + (v + c)) := by
    simp only [map_add, he]
  apply hperiod _ _ hsame
  intro hz
  have hcastzero := congrFun hz i
  change ((w i + (u i + c i) : ℤ) : ZMod m) = 0 at hcastzero
  have hc : c i = (L : ℤ) + B + 1 := rfl
  by_cases hnegative : u i < 0
  · have hpos : 0 < w i + (u i + c i) := by omega
    have hlt : w i + (u i + c i) < (m : ℤ) := by omega
    exact intCast_ne_zero_of_between hpos hlt hcastzero
  · have hmu : (m : ℤ) ≤ u i := hi (by omega)
    have hpos : 0 < w i + (u i + c i) - (m : ℤ) := by omega
    have hlt : w i + (u i + c i) - (m : ℤ) < (m : ℤ) := by omega
    apply intCast_ne_zero_of_between hpos hlt
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero, hcastzero]

end ContinuousRectangleTilings

/-!
# Finite-torus volume counting

A partition certificate is an actual bijection between the finite torus and
the disjoint union of the offset sets of its constituent tiles. Consequently
the torus cardinality is the sum of the original tile volumes. This module
proves the arithmetic contradiction used in manuscript lines 108--119; it
does not assume or assert the topological finite-torus lifting theorem.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

universe u



/-- Exact counting for a finite family of original tile offset sets. -/
theorem torus_card_eq_sum_volumes {d m : ℕ} [NeZero m]
    {palette : Finset (Box d)} {α : Type u} [Fintype α]
    (shape : α → ↥palette)
    (partition : (Fin d → ZMod m) ≃ (Σ t : α, Offset (shape t).val)) :
    m ^ d = ∑ t : α, volume (shape t).val := by
  calc
    m ^ d = Fintype.card (Fin d → ZMod m) := by
      simp [ZMod.card]
    _ = Fintype.card (Σ t : α, Offset (shape t).val) := Fintype.card_congr partition
    _ = ∑ t : α, volume (shape t).val := by simp [Fintype.card_sigma, Offset, volume]

/-- Any common divisor of the palette's tile volumes divides a tiled torus. -/
theorem common_divisor_dvd_torus_card {d m : ℕ} [NeZero m]
    {palette : Finset (Box d)} {α : Type u} [Fintype α]
    (shape : α → ↥palette)
    (partition : (Fin d → ZMod m) ≃ (Σ t : α, Offset (shape t).val))
    (p : ℕ) (hdiv : ∀ R ∈ palette, p ∣ volume R) : p ∣ m ^ d := by
  rw [torus_card_eq_sum_volumes shape partition]
  exact Finset.dvd_sum (fun t _ => hdiv (shape t).val (shape t).property)



attribute [instance] TorusPartitionCertificate.fintypeTileIndex



theorem TorusPartitionCertificate.common_divisor_dvd {d m : ℕ} [NeZero m]
    {palette : Finset (Box d)} (C : TorusPartitionCertificate palette m)
    (p : ℕ) (hdiv : ∀ R ∈ palette, p ∣ volume R) : p ∣ m ^ d :=
  common_divisor_dvd_torus_card C.shape C.partition p hdiv

theorem prime_not_dvd_successor_pow_pow {p : ℕ} (hp : Nat.Prime p) (k d : ℕ) :
    ¬ p ∣ ((p + 1) ^ k) ^ d := by
  intro h
  have hsucc : p ∣ p + 1 := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h)
  have hone : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hsucc
  exact hp.ne_one (Nat.dvd_one.mp hone)

theorem no_nonempty_partition_prime_successor_pow {d : ℕ} {palette : Finset (Box d)}
    {p : ℕ} (hp : Nat.Prime p) (hdiv : ∀ R ∈ palette, p ∣ volume R) (k : ℕ) :
    ¬ Nonempty (TorusPartitionCertificate palette ((p + 1) ^ k)) := by
  rintro ⟨C⟩
  letI : NeZero ((p + 1) ^ k) := ⟨pow_ne_zero k (Nat.succ_ne_zero p)⟩
  exact prime_not_dvd_successor_pow_pow hp k d (C.common_divisor_dvd p hdiv)

/-- The finite counting part of the volume obstruction. A separate lifting
theorem can supply partitions at the displayed prime-successor periods. -/
theorem volumeGCDOne_of_prime_successor_torus_partitions {d : ℕ}
    (palette : Finset (Box d))
    (hpartitions : ∀ p : ℕ, Nat.Prime p →
      ∃ k : ℕ, Nonempty (TorusPartitionCertificate palette ((p + 1) ^ k))) :
    VolumeGCDOne palette := by
  change palette.gcd volume = 1
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p hp hpgcd
  obtain ⟨k, hk⟩ := hpartitions p hp
  apply no_nonempty_partition_prime_successor_pow hp _ k hk
  intro R hR
  exact hpgcd.trans (Finset.gcd_dvd hR)







/-- Volume gcd one follows as soon as literal torus tilings exist at one
prime-successor period for every prime. The required existence statement is
kept explicit; it is not proved by the finite counting argument alone. -/
theorem volumeGCDOne_of_prime_successor_torus_tilings {d : ℕ}
    (palette : Finset (Box d))
    (htilings : ∀ p : ℕ, Nat.Prime p → ∃ k : ℕ,
      ∃ x : TorusSite d ((p + 1) ^ k) → TileLabel palette, IsTorusTiling x) :
    VolumeGCDOne palette := by
  apply volumeGCDOne_of_prime_successor_torus_partitions palette
  intro p hp
  obtain ⟨k, x, hx⟩ := htilings p hp
  letI : NeZero ((p + 1) ^ k) := ⟨pow_ne_zero k (Nat.succ_ne_zero p)⟩
  exact ⟨k, ⟨hx.partitionCertificate⟩⟩

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem exists_torusTiling_of_periodicOffZero {d q : ℕ} {P : Finset (Box d)}
    (hq : 1 < q) (h : HasContinuousTiling P) (x : Site d → Bool)
    (hfree : binaryOrbitClosure x ⊆ {y | IsFree y})
    (hperiod : ∀ (k : ℕ) (a b : Site d),
      torusQuotient d (q ^ k) a = torusQuotient d (q ^ k) b →
      torusQuotient d (q ^ k) a ≠ 0 → x a = x b) :
    ∃ k : ℕ, ∃ t : TorusSite d (q ^ k) → TileLabel P, IsTorusTiling t := by
  obtain ⟨f, hf, hequiv⟩ := h
  obtain ⟨W, hW⟩ := origin_label_finitely_determined_on_orbitClosure x hfree f hf
  let orbit (g : Site d) : binaryOrbitClosure x :=
    ⟨shift g x, subset_closure (Set.mem_range_self g)⟩
  have hx : IsFree x := by
    apply hfree
    have he : shift (0 : Site d) x = x := by
      funext u
      simp [shift]
    have ho : shift (0 : Site d) x ∈ binaryOrbitClosure x := (orbit 0).property
    rwa [he] at ho
  let xf : FreeBinaryShift d := ⟨x, hx⟩
  let y := (f xf).val
  have hy : IsTiling y := (f xf).property
  have horigin (u : Site d) :
      (f ⟨(orbit (-u)).val, hfree (orbit (-u)).property⟩).val 0 = y u := by
    change (f (shiftFree (-u) xf)).val 0 = y u
    rw [hequiv]
    change y (0 - -u) = y u
    simp
  have hlocal (u v : Site d) (huv : ∀ w ∈ W, x (w + u) = x (w + v)) : y u = y v := by
    rw [← horigin u, ← horigin v]
    apply hW
    intro w hw
    change x (w - -u) = x (w - -v)
    simpa using huv w hw
  let B := W.sup (fun w => (Finset.univ : Finset (Fin d)).sup (fun i => (w i).natAbs))
  have hB (w : Site d) (hw : w ∈ W) (i : Fin d) :
      -(B : ℤ) ≤ w i ∧ w i ≤ (B : ℤ) := by
    have ha : (w i).natAbs ≤ B :=
      (Finset.le_sup (f := fun j : Fin d => (w j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun z : Site d => Finset.univ.sup (fun j => (z j).natAbs)) hw)
    omega
  let L := P.sup (fun R => (Finset.univ : Finset (Fin d)).sup (fun i => (R i : ℕ)))
  have hL (R : Box d) (hR : R ∈ P) (i : Fin d) : (R i : ℕ) ≤ L :=
    (Finset.le_sup (f := fun j : Fin d => (R j : ℕ)) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun S : Box d => Finset.univ.sup (fun j => (S j : ℕ))) hR)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (L + B + 1)) hq
  letI : NeZero (q ^ k) := ⟨pow_ne_zero k (by omega)⟩
  exact ⟨k, exists_torusTiling_of_finite_rule x y hy hL W hB hk hlocal (hperiod k)⟩

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem adicDivisible_iff_torusQuotient_eq_zero {d q k : ℕ} (u : Site d) :
    AdicDivisible q k u ↔ torusQuotient d (q ^ k) u = 0 := by
  constructor
  · intro hu
    funext i
    change (u i : ZMod (q ^ k)) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    simpa only [Nat.cast_pow] using hu i
  · intro hu i
    change (q : ℤ) ^ k ∣ u i
    have hi := congrFun hu i
    change (u i : ZMod (q ^ k)) = 0 at hi
    simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hi

theorem adicConfiguration_periodicOffZero {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (k : ℕ) (a b : Site d) (hab : torusQuotient d (q ^ k) a = torusQuotient d (q ^ k) b)
    (ha : torusQuotient d (q ^ k) a ≠ 0) :
    adicConfiguration q hq a = adicConfiguration q hq b := by
  have hanot : ¬ AdicDivisible q k a :=
    fun h => ha ((adicDivisible_iff_torusQuotient_eq_zero a).mp h)
  have hsub : AdicDivisible q k (a - b) :=
    (adicDivisible_iff_torusQuotient_eq_zero (a - b)).mpr (by rw [map_sub, hab, sub_self])
  have h' := adicConfiguration_sub_of_divisible q hq hanot hsub
  have hcancel : a - (a - b) = b := by abel
  rw [hcancel] at h'
  exact h'.symm

/-- The uniform-power-period case of the finite-torus transfer for this tiling space. -/
theorem HasContinuousTiling.exists_torusTiling {d q : ℕ} {P : Finset (Box d)}
    (h : HasContinuousTiling P) (hq : 2 ≤ q) :
    ∃ k : ℕ, ∃ t : TorusSite d (q ^ k) → TileLabel P, IsTorusTiling t := by
  let x := adicConfiguration (d := d) q hq
  have hsep := adicConfiguration_finite_separation (d := d) q hq
  have hfree : binaryOrbitClosure x ⊆ {y | IsFree y} :=
    binaryOrbitClosure_subset_free_of_finite_separation x hsep
  exact exists_torusTiling_of_periodicOffZero hq h x hfree
    (adicConfiguration_periodicOffZero q hq)

/-- The volume gcd obstruction for a continuous tiling of the free binary shift. -/
theorem HasContinuousTiling.volumeGCDOne {d : ℕ} {P : Finset (Box d)}
    (h : HasContinuousTiling P) : VolumeGCDOne P := by
  apply volumeGCDOne_of_prime_successor_torus_tilings P
  intro p hp
  exact h.exists_torusTiling (q := p + 1) (by have := hp.two_le; omega)

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem HasContinuousTiling.twoAxisCondition_of_planarBarObstruction
    (hbar : ∀ p q : ℕ+, Nat.Prime (p : ℕ) → Nat.Prime (q : ℕ) →
      ¬ HasContinuousTiling ({axisBar (0 : Fin 2) p, axisBar (1 : Fin 2) q} : Finset (Box 2)))
    {d : ℕ} {P : Finset (Box d)} (h : HasContinuousTiling P) :
    TwoAxisCondition P := by
  by_contra hP
  obtain ⟨i, j, p, q, hij, hp, hq, ht⟩ := orthogonalBars_of_not_twoAxisCondition h hP
  exact hbar p q hp hq (hasContinuousPlanarBars_of_orthogonalBars i j hij p q ht)

/-- Assemble the classification once the planar obstruction and the
    four-dimensional positive construction are available. -/
theorem classification_of_planarBarObstruction_and_four
    (hbar : ∀ p q : ℕ+, Nat.Prime (p : ℕ) → Nat.Prime (q : ℕ) →
      ¬ HasContinuousTiling ({axisBar (0 : Fin 2) p, axisBar (1 : Fin 2) q} : Finset (Box 2)))
    (hfour : ∀ Q : Finset (Box 4),
      Q.Nonempty → VolumeGCDOne Q → TwoAxisCondition Q → HasContinuousTiling Q)
    (d : ℕ) (hd_min : 1 ≤ d) (hd_max : d ≤ 4)
    (P : Finset (Box d)) (hP : P.Nonempty) :
    HasContinuousTiling P ↔ VolumeGCDOne P ∧ TwoAxisCondition P := by
  constructor
  · intro h
    exact ⟨h.volumeGCDOne, h.twoAxisCondition_of_planarBarObstruction hbar⟩
  · rintro ⟨hvol, htwo⟩
    exact sufficient_through_four_of_four hfour hd_min hd_max hP hvol htwo

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings





/-- Only four-dimensional sufficiency is needed to complete the classification
in dimensions one to four. -/
theorem classification_of_four_dimensional_sufficiency
    (hfour : ∀ Q : Finset (Box 4),
      Q.Nonempty → VolumeGCDOne Q → TwoAxisCondition Q → HasContinuousTiling Q)
    (d : ℕ) (hd_min : 1 ≤ d) (hd_max : d ≤ 4)
    (P : Finset (Box d)) (hP : P.Nonempty) :
    HasContinuousTiling P ↔ VolumeGCDOne P ∧ TwoAxisCondition P :=
  classification_of_planarBarObstruction_and_four BarCocycle.noContinuousPlanarBars
    hfour d hd_min hd_max P hP

end ContinuousRectangleTilings

/-!
# Geometric cutoffs chosen before the common period

Fix the least common multiple of the original side lengths once. Every
admissible period is a multiple of it. All periodic geometry cutoffs can
therefore be chosen once at that fixed period, before choosing a larger
working period.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings









/-- Choose a common period after the geometric cutoff, with no circular
dependence between their existential choices. -/
theorem exists_admissible_period_ge {d : ℕ} (P : Finset (Box d)) (C : ℕ) :
    ∃ M : ℕ, 0 < M ∧ C ≤ M ∧ ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M := by
  refine ⟨leastSidePeriod P * (C + 1), Nat.mul_pos (leastSidePeriod_pos P) (Nat.succ_pos C), ?_, ?_⟩
  · calc C ≤ C + 1 := Nat.le_succ C
         _ = 1 * (C + 1) := (Nat.one_mul _).symm
         _ ≤ leastSidePeriod P * (C + 1) := Nat.mul_le_mul_right _ (leastSidePeriod_pos P)
  · intro R hR i
    exact (side_dvd_leastSidePeriod hR i).trans (dvd_mul_right _ _)











end ContinuousRectangleTilings

end

/-! Positively fill literal phase-matched stream joins across a movie cut. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

/-- Two periodic directions allow a straight stream to join through
any periodic length, including zero. Only the other two widths need
the positive planar threshold. -/
theorem TwoAxisCondition.exists_originalStreamJoin_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (F : HalfOpenLatticeBox 3),
      (∀ j, F.lower j ≤ F.upper j) →
      (∀ j, movie.succAbove j ≠ normal → (minimum : ℤ) ≤ F.upper j - F.lower j) →
      (∀ j, movie.succAbove j = normal → (M : ℤ) ∣ F.upper j - F.lower j) →
      ∀ (start : ℤ) (height before after : ℕ), before ≤ height →
      M ∣ height → Nat.ModEq M before after →
      let oldTail := extrudedRegion movie (start + (before : ℤ)) (height - before) F.finsetCells
      let nextPrefix := extrudedRegion movie (start + (height : ℤ)) after F.finsetCells
      Disjoint oldTail nextPrefix ∧ FiniteRegionTiling P (oldTail ∪ nextPrefix) := by
  have hComplement : ∀ i j : Fin 4, i ≠ j →
      ∃ a b : Fin 4, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
        ∀ k : Fin 4, k ≠ a → k ≠ b → k = i ∨ k = j := by decide
  obtain ⟨a, b, hab, haM, haN, hbM, hbN, hRest⟩ := hComplement movie normal hne.symm
  obtain ⟨cutoff, fill⟩ := hP.exists_twoAxisBandTiling_threshold hab
  let minimum := cutoff + 1
  refine ⟨minimum, Nat.succ_pos _, ?_⟩
  intro M hM F hF hWide hNormal start height before after hFit hHeight hPhase oldTail nextPrefix
  let len := height - before + after
  have hPeriod : M ∣ len := phaseCorrect_join_length_dvd M height before after hFit hHeight hPhase
  let t := start + (before : ℤ)
  let B := extrudedBox movie t len F
  have hCut : t + ((height - before : ℕ) : ℤ) = start + (height : ℤ) := by
    dsimp only [t]
    rw [Nat.cast_sub hFit]
    ring
  have hJoin := extrudedRegion_append movie F.finsetCells t (height - before) after
  rw [hCut] at hJoin
  refine ⟨hJoin.1, ?_⟩
  change FiniteRegionTiling P
    (extrudedRegion movie t (height - before) F.finsetCells ∪ extrudedRegion movie (start + (height : ℤ)) after F.finsetCells)
  rw [hJoin.2, extrudedRegion_box]
  have hW (k : Fin 4) (hm : k ≠ movie) (hn : k ≠ normal) : (cutoff : ℤ) ≤ B.upper k - B.lower k := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
    change (cutoff : ℤ) ≤ (extrudedBox movie t len F).upper (movie.succAbove j) -
      (extrudedBox movie t len F).lower (movie.succAbove j)
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    exact (Int.ofNat_le.mpr (Nat.le_succ cutoff)).trans (hWide j hn)
  have hOrd (j : Fin 4) : B.lower j ≤ B.upper j := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · subst j
      simp [B]
    · simpa only [B, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hF k
  have hMDiv : (M : ℤ) ∣ B.upper movie - B.lower movie := by
    simpa only [B, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      Int.natCast_dvd_natCast.mpr hPeriod
  have hNDiv : (M : ℤ) ∣ B.upper normal - B.lower normal := by
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    rw [← hj]
    simpa only [B, extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hNormal j hj
  apply fill B (hW a haM haN) (hW b hbM hbN) hOrd
  intro R hR k hk hkb
  exact (Int.natCast_dvd_natCast.mpr (hM R hR k)).trans
    ((hRest k hk hkb).elim (fun h => h.symm ▸ hMDiv) (fun h => h.symm ▸ hNDiv))

end ContinuousRectangleTilings

end

/-! Straight continuations through the phases preceding or following a recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings






/-- An output clip, a periodic middle gap and the complementary input
clip form one literal positively tiled lane. -/
theorem TwoAxisCondition.exists_streamClipBridge_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) (F : HalfOpenLatticeBox 3),
        (∀ j, F.lower j ≤ F.upper j) →
        (∀ j, movie.succAbove j ≠ normal → (minimum : ℤ) ≤ F.upper j - F.lower j) →
        (∀ j, movie.succAbove j = normal → (M : ℤ) ∣ F.upper j - F.lower j) →
        ∀ (face : ℤ) (before gap after : ℕ), M ∣ gap → M ∣ before + after →
        let old := extrudedRegion movie (face - (before : ℤ)) before F.finsetCells
        let middle := extrudedRegion movie face gap F.finsetCells
        let next := extrudedRegion movie (face + (gap : ℤ)) after F.finsetCells
        Disjoint old middle ∧ Disjoint (old ∪ middle) next ∧
          FiniteRegionTiling P ((old ∪ middle) ∪ next) := by
  obtain ⟨minimum, hMin, fill⟩ := hP.exists_originalStreamJoin_four movie normal hne
  refine ⟨minimum, hMin, ?_⟩
  intro M hM F hF hWide hPer face before gap after hGap hSum old middle next
  let start := face - (before : ℤ)
  have hA := extrudedRegion_append movie F.finsetCells start before gap
  have hB := extrudedRegion_append movie F.finsetCells start (before + gap) after
  have hCut₁ : start + (before : ℤ) = face := by dsimp only [start]; ring
  have hCut₂ : start + ((before + gap : ℕ) : ℤ) = face + (gap : ℤ) := by
    rw [Nat.cast_add, ← add_assoc, hCut₁]
  rw [hCut₁] at hA
  rw [hCut₂, ← hA.2] at hB
  refine ⟨hA.1, hB.1, ?_⟩
  change FiniteRegionTiling P
    ((extrudedRegion movie start before F.finsetCells ∪ extrudedRegion movie face gap F.finsetCells) ∪
      extrudedRegion movie (face + (gap : ℤ)) after F.finsetCells)
  rw [hB.2]
  have hDiv : M ∣ (before + gap) + after := by
    rw [show (before + gap) + after = (before + after) + gap by omega]
    exact dvd_add hSum hGap
  have h := (fill M hM F hF hWide hPer start ((before + gap) + after) 0 0 (Nat.zero_le _)
    hDiv (Nat.ModEq.refl _)).2
  have hEmpty (s : ℤ) : extrudedRegion movie s 0 F.finsetCells = ∅ := by
    ext u
    rw [mem_extrudedRegion]
    simp only [Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]
    rintro ⟨lo, hi, _⟩
    omega
  simpa only [Nat.cast_zero, add_zero, Nat.sub_zero, hEmpty, Finset.union_empty] using h

end ContinuousRectangleTilings

end

/-! One actual continuously reserved stream span between two exposed ports. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings



namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}

















theorem exists_uniform_positive {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (X : StraightMovieBridge M movie),
      (∀ j ≠ X.outgoing.normal, (minimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells := by
  let localFill (j : Fin 3) := hP.exists_streamClipBridge_four movie (movie.succAbove j) (Fin.succAbove_ne _ _)
  let minimum : ℕ := (Finset.univ.sup fun j => (localFill j).choose) + 1
  refine ⟨minimum, Nat.succ_pos _, ?_⟩
  intro M hM X hWide
  let normal := X.outgoing.normal
  have hBound : ((localFill normal).choose : ℤ) ≤ (minimum : ℤ) :=
    Int.ofNat_le.mpr ((Finset.le_sup (f := fun j => (localFill j).choose)
      (Finset.mem_univ normal)).trans (Nat.le_succ _))
  have hWide' (j : Fin 3) (hj : movie.succAbove j ≠ movie.succAbove normal) :
      ((localFill normal).choose : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j :=
    hBound.trans (hWide j (fun h => hj (congrArg movie.succAbove h)))
  have hPer (j : Fin 3) (hj : movie.succAbove j = movie.succAbove normal) :
      (M : ℤ) ∣ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j := by
    have he : j = X.outgoing.normal := Fin.succAbove_right_injective hj
    simpa only [he] using X.outgoing.periodic
  have h := (localFill normal).choose_spec.2 M hM X.outgoing.footprint X.outgoing.ordered
    hWide' hPer X.cut X.outgoing.width X.gap X.arrivalWidth X.gap_dvd X.widths
  have hStart : X.cut - (X.outgoing.width : ℤ) = X.outgoing.start := by unfold cut; ring
  have hArrive : X.cut + (X.gap : ℤ) = X.arrival := by rw [X.gap_cast]; ring
  have hTile := h.2.2
  rw [hStart, hArrive] at hTile
  exact hTile










end StraightMovieBridge
end ContinuousRectangleTilings

end

/-! Exact collars adjacent to each physical event cut. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.EventInterval



theorem recodingWindow_width (B : EventInterval) (forward : Bool) (height : ℕ) :
    (B.recodingWindow forward height).width = height := by
  apply Int.ofNat_inj.mp
  rw [(B.recodingWindow forward height).width_cast]
  cases forward <;> simp [recodingWindow]











end ContinuousRectangleTilings.EventInterval

/-! Select each real recoding collar on the collector-facing side of its
original physical band. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)





theorem recodingInterval_width (C : Finset (PhysicalMovieEvent ι)) :
    (S.recodingInterval C).width = S.recodingHeight :=
  EventInterval.recodingWindow_width _ _ _















theorem distinct_event_order_with_recoding (C D : Finset (PhysicalMovieEvent ι))
    (hC : C ∈ S.clusters) (hD : D ∈ S.clusters) (hne : C ≠ D) :
    (S.band C).upper + 2 * (S.recodingHeight : ℤ) < (S.band D).lower ∨
      (S.band D).upper + 2 * (S.recodingHeight : ℤ) < (S.band C).lower := by
  have hMem (p : Finset (PhysicalMovieEvent ι)) (hp : p ∈ S.clusters) : p ∈ S.ordered := by
    rw [← S.order_cover, List.mem_toFinset] at hp
    exact hp
  obtain ⟨j, hj, hLeft⟩ := List.getElem_of_mem (hMem C hC)
  obtain ⟨k, hk, hRight⟩ := List.getElem_of_mem (hMem D hD)
  have ne : j ≠ k := by
    intro h
    subst k
    exact hne (hLeft.symm.trans hRight)
  rcases lt_or_gt_of_ne ne with h | h
  · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated j k hj hk h
    rw [hLeft, hRight] at ho
    exact Or.inl ho
  · have ho := List.pairwise_iff_getElem.mp S.order_recoding_separated k j hk hj h
    rw [hLeft, hRight] at ho
    exact Or.inr ho



end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The upper cap either has its own inward recoding window or shares
the window of the unique final event that is too close to the cap. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem collector_recoding_margin :
    S.time.lo + (length : ℤ) + (S.recodingHeight : ℤ) ≤ A.upper movie - (top : ℤ) := by
  have h := S.time.collector_right_margin
  have hR : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
  omega

theorem upperCap_recoding_alternatives :
    let finish := A.upper movie - (top : ℤ)
    let cutoff := finish - (S.recodingHeight : ℤ)
    (∀ C ∈ S.clusters, (S.band C).upper ≤ cutoff) ∨
    ∃ C ∈ S.clusters, cutoff < (S.band C).upper ∧ S.towardCollector C = false ∧
      ∀ D ∈ S.clusters, D ≠ C → (S.band D).upper + 2 * (S.recodingHeight : ℤ) < (S.band C).lower := by
  intro finish cutoff
  have hMargin := S.collector_recoding_margin
  by_cases hClear : ∀ C ∈ S.clusters, (S.band C).upper ≤ cutoff
  · exact Or.inl hClear
  · push Not at hClear
    obtain ⟨C, hC, hNear⟩ := hClear
    have hDir : S.towardCollector C = false := by
      by_contra hd
      have he : S.towardCollector C = true := Bool.eq_true_of_not_eq_false hd
      have hRec := S.towardCollector_readback C hC
      simp only [he, if_true] at hRec
      have hu : (S.band C).upper ≤ runBandUpper A movie top (S.band C) := by
        unfold runBandUpper
        split <;> omega
      dsimp only [cutoff, finish] at hNear
      omega
    refine Or.inr ⟨C, hC, hNear, hDir, ?_⟩
    intro D hD hne
    have hD' := S.band_bounds D hD
    rcases S.distinct_event_order_with_recoding D C hD hC hne with h | h
    · exact h
    · dsimp only [cutoff, finish] at hNear
      omega

/-- If every event is far enough from the cap, the entire fixed-height
inward collar uses the same source phase and the actual last gap. -/
theorem upperCap_standalone_recoding
    (hClear : ∀ C ∈ S.clusters,
      (S.band C).upper ≤ A.upper movie - (top : ℤ) - (S.recodingHeight : ℤ)) :
    ∃ R : EventInterval,
      R.lower = A.upper movie - (top : ℤ) - (S.recodingHeight : ℤ) ∧
      R.upper = A.upper movie - (top : ℤ) ∧ R.width = S.recodingHeight ∧
      A.lower movie + (bottom : ℤ) ≤ R.lower ∧
      S.time.lo + (length : ℤ) ≤ R.lower ∧
      (∀ C ∈ S.clusters, (S.band C).upper ≤ R.lower) ∧
      R.lower ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] ∧
      R.upper ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
  have hMargin := S.collector_recoding_margin
  let finish := A.upper movie - (top : ℤ)
  let start := A.lower movie + (bottom : ℤ)
  let R : EventInterval := ⟨finish - (S.recodingHeight : ℤ), finish, by omega⟩
  have hWidth : R.width = S.recodingHeight := by
    apply Int.ofNat_inj.mp
    rw [R.width_cast]
    change finish - (finish - (S.recodingHeight : ℤ)) = _
    omega
  let T := S.time.chronology
  have hEnd := T.phase T.count le_rfl
  rw [T.final] at hEnd
  have hPer : (M : ℤ) ∣ (S.recodingHeight : ℤ) := by exact_mod_cast S.recoding_periodic
  have hBeg : R.lower ≡ start [ZMOD (M : ℤ)] := by
    change finish - (S.recodingHeight : ℤ) ≡ start [ZMOD (M : ℤ)]
    simpa only [sub_zero] using hEnd.sub (Int.modEq_zero_iff_dvd.mpr hPer)
  have hTime := S.time.within.1
  refine ⟨R, rfl, rfl, hWidth, ?_, ?_, hClear, hBeg, hEnd⟩
  · change start ≤ finish - (S.recodingHeight : ℤ)
    dsimp only [start, finish]
    omega
  · change S.time.lo + (length : ℤ) ≤ finish - (S.recodingHeight : ℤ)
    dsimp only [finish]
    omega

end ContinuousRectangleTilings.ScheduledDirectionalMovie

/-! The actual upper cap uses either a standalone inward collar or
the collector-facing collar of the unique last event core. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem exists_upperCapRecodingWindow : Nonempty (UpperCapRecodingWindow S) := by
  rcases S.upperCap_recoding_alternatives with hClear | ⟨C, hC, hNear, hDir, hLast⟩
  · obtain ⟨W, _, hUpper, hWidth, hLower, hCollector, hCores, _, _⟩ := S.upperCap_standalone_recoding hClear
    exact ⟨⟨W, hWidth, ⟨hLower, hUpper.le⟩, hCollector, hUpper ▸ Int.ModEq.refl _,
      Or.inl ⟨hUpper, hCores⟩⟩⟩
  · have hBefore : S.time.lo + (length : ℤ) ≤ (S.recodingInterval C).lower := by
      have h := S.towardCollector_readback C hC
      simp only [hDir, Bool.false_eq_true, if_false] at h
      have hLow : runBandLower A movie bottom (S.band C) ≤ (S.band C).lower := by
        unfold runBandLower
        split <;> omega
      have hGap : (S.recodingHeight : ℤ) ≤ gap := Int.ofNat_le.mpr S.recoding_fits_collector_gap
      simp only [recodingInterval, hDir, EventInterval.recodingWindow, Bool.false_eq_true, if_false]
      omega
    have hFinish : A.upper movie - (top : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)] := by
      have h := S.time.chronology.phase S.time.chronology.count le_rfl
      rw [S.time.chronology.final] at h
      exact h
    exact ⟨⟨S.recodingInterval C, S.recodingInterval_width C, S.recodingInterval_inside C hC,
      hBefore, (S.recodingInterval_phases C hC).2.trans hFinish.symm,
      Or.inr ⟨C, hC, hNear, hDir, rfl, hLast⟩⟩⟩

end ScheduledDirectionalMovie

namespace UpperCapRecodingWindow



variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}









end UpperCapRecodingWindow
end ContinuousRectangleTilings

end

/-! Retime completed outside and cap channels directly to their selected
collector cells while preserving their original emitted clips. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical

theorem outsideFamilyCollectorSlots_of_positive
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {transverse : ℕ}
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (transverse : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells) :
    ∀ {α : Type} (old : α → StraightMovieBridge M movie) (edge : ℤ)
      (hEdge : ∀ p, (old p).arrival = edge)
      {left right : ℤ} (C : LiteralMovieChronology left right M) (forward : Bool),
    C.count = 3 * (M : ℕ) →
    edge ≤ (if forward then left else -right) →
    edge ≡ (if forward then left else -right) [ZMOD (M : ℤ)] →
    (∀ p j, j ≠ (old p).outgoing.normal →
      (transverse : ℤ) ≤ (old p).outgoing.footprint.upper j - (old p).outgoing.footprint.lower j) →
    (∀ p k, k < C.count → (old p).arrivalWidth ≤ (C.cell k).width) →
    ∃ Y : α → StraightMovieBridge M movie,
      (∀ p, (Y p).outgoing = (old p).outgoing ∧ (Y p).arrivalWidth = (old p).arrivalWidth ∧
        edge ≤ (Y p).arrival ∧ FiniteRegionTiling P (Y p).cells ∧
        ((Y p).cells.filter fun u => u movie < edge) = ((old p).cells.filter fun u => u movie < edge)) ∧
      (if forward then
        ∀ p, (Y p).arrival = (C.cell (actualCollectorReceive Y p)).lower ∧
          (Y p).arrivalWidth ≤ (C.cell (actualCollectorReceive Y p)).width
      else
        let R (p : α) := (Y p).reflect 0
        ∀ p, (R p).cut = (C.cell (actualCollectorEmit R p)).upper ∧
          (R p).outgoing.width ≤ (C.cell (actualCollectorEmit R p)).width) := by
  intro α old edge hEdge left right C forward hCount hBefore hPhase hWide hWidth
  let index (p : α) := (collectorPhaseIndex M (old p).outgoing.phaseGroup).val
  let slot (p : α) := if forward then (C.cell (index p)).lower else -(C.cell (index p)).upper
  have hIndex (p : α) : index p < C.count := hCount.symm ▸ (collectorPhaseIndex M _).isLt
  have hTime (p : α) : edge ≤ slot p := by
    have h := C.cell_bounds (hIndex p)
    cases forward
    · simp only [Bool.false_eq_true, if_false, slot] at hBefore ⊢
      omega
    · exact hBefore.trans h.1
  have hSlot (p : α) : edge ≡ slot p [ZMOD (M : ℤ)] := by
    have hUpper := C.phase (index p + 1) (Nat.succ_le_of_lt (hIndex p))
    have hEnd := C.phase C.count le_rfl
    rw [← C.cell_upper (hIndex p)] at hUpper
    rw [C.final] at hEnd
    have hLower := C.phase (index p) (hIndex p).le
    rw [← C.cell_lower (hIndex p)] at hLower
    cases forward
    · exact hPhase.trans (hEnd.trans hUpper.symm).neg
    · exact hPhase.trans hLower.symm
  let Y (p : α) := (old p).withLaterArrival (slot p) ((hEdge p).symm ▸ hTime p) ((hEdge p).symm ▸ hSlot p)
  refine ⟨Y, fun p => ⟨rfl, rfl, hTime p, tile _ (hWide p), ?_⟩, ?_⟩
  · exact (old p).withLaterArrival_before _ _ _ _ (hEdge p).symm.le
  · cases forward
    · intro p
      change 0 - ((Y p).arrival + ((Y p).arrivalWidth : ℤ)) + ((Y p).arrivalWidth : ℤ) =
        (C.cell (index p)).upper ∧ (old p).arrivalWidth ≤ (C.cell (index p)).width
      refine ⟨?_, hWidth p _ (hIndex p)⟩
      change 0 - (-(C.cell (index p)).upper + ((Y p).arrivalWidth : ℤ)) + ((Y p).arrivalWidth : ℤ) = _
      omega
    · exact fun p => ⟨rfl, hWidth p _ (hIndex p)⟩



end ContinuousRectangleTilings.StraightMovieBridge

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))







end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

end

/-! Separate the early directional minimum, the bounded source catalogue,
and the late geometry of the actual punctured box. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







namespace RealizedMovieSizing

variable {M : ℕ+} {floor : MovieEarlyFloors} {early : MovieEarlySizes M floor} (B : RealizedMovieSizing early)













end RealizedMovieSizing



theorem hasContinuousTiling_four_of_largePeriodDirectionalFillers {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P) (threshold : ℕ)
    (fill : ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
      HasUniformDirectionalFiller P M (3 : Fin 4)) : HasContinuousTiling P := by
  obtain ⟨period, hPos, hThreshold, hSides⟩ := exists_admissible_period_ge P threshold
  exact hasContinuousTiling_four_of_uniformDirectionalFiller hV hP hPos hSides (fill ⟨period, hPos⟩ hSides hThreshold)

end ContinuousRectangleTilings

end

/-! The actual machine dimensions determine the late room and bank
thresholds. The width-first scheduler can choose an ambient box only
after those thresholds have been computed. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualOutsideRoomFloors







end ActualOutsideRoomFloors



namespace ActualMachineGridBankScalars







theorem choose_bank_bounds (M bankMesh : ℕ+) (E : ActualMachineEarlyScalars)
    (L : ActualMachineCollarScalars) (F : ActualOutsideRoomFloors)
    (oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient : ℕ) :
    let B := choose M bankMesh E L F oldBound width depth exteriorFat exteriorClearance centerGuard centerAmbient
    (bankMesh : ℕ) ∣ B.bankSide ∧ 0 < B.bankSide ∧ E.rawBound + (M : ℕ) + 2 * B.slack ≤ B.bankSide ∧
      F.laneGap ≤ B.slack ∧ B.reserveGap ≤ B.bankGap ∧
      2 * B.grow + 1 ≤ B.reserveGap ∧ 4 * B.exteriorMesh + B.grow + 1 ≤ B.reserveGap ∧
      centerGuard ≤ B.reserveGap ∧ L.sourceGap ≤ (B.reserveGap : ℤ) ∧
      4 * B.exteriorMesh ≤ B.bankMargin ∧ centerGuard ≤ B.bankMargin ∧ E.clearance ≤ B.bankMargin ∧
      4 * B.exteriorMesh ≤ B.outerMargin ∧ centerGuard ≤ B.outerMargin ∧
      max L.guard (E.clearance : ℤ) ≤ (B.outerMargin : ℤ) := by
  intro B
  have hSupport : max F.laneSide (E.rawBound + (M : ℕ) + 2 * B.slack) + 1 ≤ B.bankSide :=
    Nat.le_mul_of_pos_left _ bankMesh.pos
  have hGapL : L.sourceGap.toNat ≤ B.reserveGap :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hWallL : L.guard.toNat ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hWallEarly : E.clearance ≤ B.outerMargin :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨dvd_mul_right _ _, (Nat.succ_pos _).trans_le hSupport,
    (le_max_right _ _).trans ((Nat.le_succ _).trans hSupport), le_max_right _ _, le_max_right _ _,
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_left _ _).trans (le_max_right _ _), ?_,
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  · have h := Int.ofNat_le.mpr hGapL
    omega
  · exact max_le (by have h := Int.ofNat_le.mpr hWallL; omega) (Int.ofNat_le.mpr hWallEarly)





end ActualMachineGridBankScalars



end ContinuousRectangleTilings

end

/-! Choose the early source dimensions and cap height before the physical
minimum and run bound. Choose the recoding time from the port counts,
then select the positive collar's guards and geometric room sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



namespace ActualCapStartupScalars

variable {M : ℕ+} (E : ActualCapStartupScalars M)



theorem topFloor_bounds : E.emitterTop ≤ E.topFloor ∧ E.nativeTop ≤ E.topFloor ∧
    E.lookaheadTop ≤ E.topFloor ∧ E.attachedTop ≤ E.topFloor ∧ E.standaloneTop ≤ E.topFloor := by
  unfold topFloor
  omega





end ActualCapStartupScalars



namespace ActualCapLateScalars

variable {M : ℕ+} (L : ActualCapLateScalars M)















end ActualCapLateScalars













end ContinuousRectangleTilings

end

/-! Choose the common early physical minimum before the outside inventory.
The actual machine, cap and ordinary event compilers retain their exact
count-first contracts after the protected scheduler chooses its widths. -/

set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags
open scoped Classical


















theorem ActualDirectionalMovieStartup.exterior_le_sourceGuard
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie)
    {physicalBound rawBound physicalCount sourceCount : ℕ}
    (budget : ParkedCollectorCenterBudget P M movie U.cutoff U.machine.terminalWidth U.capMinimum U.workingScale
      U.machine.rawBound U.machine.phasePad physicalBound rawBound physicalCount sourceCount U.kAxis U.oldFat U.oldClear) :
    U.machine.exteriorMinimum ≤ budget.numerics.sourceGuard := by
  have h := budget.numerics.source_short_wall
  rw [budget.numerics.loss_eq, middleCollectorLoss] at h
  have hp := U.exterior_pad
  omega

end ContinuousRectangleTilings

end

/-! Keep the original cohort rooms when the actual stored inventory is normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}





/-- Every currently stored footprint belongs to its retained original local
room. It may occur in several templates; the literal finite union counts
each site once and does not change the inventory. -/
theorem footprintSupport_restrictKeys_biUnion {σ : Type} [Fintype σ]
    (A : ArrayBoundary P movie scale) (template : σ → ArrayBoundary P movie scale)
    (hCover : A.carriers ⊆ Finset.univ.biUnion (fun p => (template p).carriers)) :
    A.footprintSupport =
      Finset.univ.biUnion (fun p => (A.restrictKeys (template p).carriers).footprintSupport) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (hCover hp)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_inter.mpr ⟨hp, hq⟩, hx⟩⟩
  · intro hx
    obtain ⟨q, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_inter.mp hp).1, hx⟩

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

/-- Construct the genuine positive stationary room atlas for the actual
prefix (including a periodic representative), using retained original local
cohort rooms. Their mesh cuts are preserved; entire shared endpoint
compartments need not have the native event mesh. -/
theorem exists_positiveHeldRoomAtlas_of_actual_prefix
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ bound : ℕ, ∃ gap depth : ℕ,
      ∀ {σ : Type} [Fintype σ] (B : HalfOpenLatticeBox 3) (phase : Site 3)
        (mesh fat actualGap : ℕ) (room : σ → HalfOpenLatticeBox 3)
        (template : σ → ArrayBoundary P movie scale) (held : ArrayBoundary P movie scale)
        (long : σ → Fin 3),
      0 < mesh → fat ≤ mesh → (M : ℕ) ∣ mesh → gap ≤ actualGap → depth ≤ mesh →
      held.carriers ⊆ Finset.univ.biUnion (fun p => (template p).carriers) →
      (∀ p, (template p).carriers.card ≤ bound) →
      (∀ p q, q ∈ (template p).carriers → ∀ j,
        (room p).lower j + (actualGap : ℤ) ≤ (arrayFootprint movie ((template p).atom q) scale).lower j ∧
        (arrayFootprint movie ((template p).atom q) scale).upper j + (actualGap : ℤ) ≤ (room p).upper j) →
      (∀ p, ((template p).carriers : Set (ArrayCarrier P)).Pairwise fun q r =>
        (arrayFootprint movie ((template p).atom q) scale).SeparatedBy
          (arrayFootprint movie ((template p).atom r) scale) (actualGap : ℤ)) →
      (∀ p j, (room p).upper j - (room p).lower j = (mesh : ℤ)) →
      (∀ p j, (room p).lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧
        (room p).upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
      (∀ p j, B.lower j + (max fat 1 : ℕ) ≤ (room p).lower j ∧
        (room p).upper j + (max fat 1 : ℕ) ≤ B.upper j) →
      (Pairwise fun p q => (room p).SeparatedBy (room q) 1) →
      ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (mesh + 2)
          (fun p => (held.restrictKeys (template p).carriers).footprintSupport) long,
        atlas.box = room ∧ held.footprintSupport = Finset.univ.biUnion
          (fun p => (held.restrictKeys (template p).carriers).footprintSupport) := by
  obtain ⟨D, hD, build⟩ := exists_positiveHeldRoomAtlas_three hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, build⟩ := build M hM hDM
  refine ⟨minimum, hMin, fun scale hScale bound => ?_⟩
  obtain ⟨gap, depth, build⟩ := build scale hScale bound
  refine ⟨gap, depth, ?_⟩
  intro σ _ B phase mesh fat actualGap room template held long hMesh hFat hPeriod hGap hDepth
    hCover hCount hClear hPair hWidth hGrid hInset hApart
  let actual (p : σ) := held.restrictKeys (template p).carriers
  obtain ⟨atlas, hBox⟩ := build B phase mesh fat actualGap room actual long hMesh hFat hPeriod hGap hDepth
    (fun p => (Finset.card_le_card Finset.inter_subset_right).trans (hCount p))
    (fun p q hq j => hClear p q (Finset.mem_inter.mp hq).2 j)
    (fun p _ hq _ hr hne => hPair p (Finset.mem_inter.mp hq).2 (Finset.mem_inter.mp hr).2 hne)
    hWidth hGrid hInset hApart
  exact ⟨atlas, hBox, held.footprintSupport_restrictKeys_biUnion template hCover⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! The next ordinary event sees the same local holding rooms originally
used by its predecessors, even when their array heights have changed. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



namespace CausalHoldingRoomCatalogue

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events mesh gap : ℕ}
  {B : MovieEndpointTag M events → HalfOpenLatticeBox 3}
  {stored born next : ArrayBoundary P movie scale}













theorem grid_phase (H : CausalHoldingRoomCatalogue B mesh gap stored) (z : H.Slot) (j : Fin 3) :
    (H.room z).lower j ≡ 0 [ZMOD (mesh : ℤ)] ∧ (H.room z).upper j ≡ 0 [ZMOD (mesh : ℤ)] :=
  ⟨Int.modEq_zero_iff_dvd.mpr (H.grid z j).1, Int.modEq_zero_iff_dvd.mpr (H.grid z j).2⟩

end CausalHoldingRoomCatalogue
end ContinuousRectangleTilings.ProjectedArray

end

/-! Keep the positive held and bank boxes literally fixed in the ordinary event atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton
open scoped Classical







theorem exists_positiveCausalHoldingRoomAtlas_three
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale : ℕ, minimum ≤ scale → ∀ bound : ℕ, ∃ neededGap depth : ℕ,
    ∀ {events : ℕ} (B : HalfOpenLatticeBox 3)
      (compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3)
      (mesh fat actualGap : ℕ) (held : ArrayBoundary P movie scale)
      (H : CausalHoldingRoomCatalogue compartments mesh actualGap held)
      (long : H.Slot → Fin 3),
      0 < mesh → fat ≤ mesh → (M : ℕ) ∣ mesh → neededGap ≤ actualGap → depth ≤ mesh →
      (∀ p, (H.template p).carriers.card ≤ bound) →
      (∀ tag j, B.lower j + (max fat 1 : ℕ) ≤ (compartments tag).lower j ∧
        (compartments tag).upper j + (max fat 1 : ℕ) ≤ B.upper j) →
      ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (mesh + 2)
        (fun p => (held.restrictKeys (H.template p).carriers).footprintSupport) long,
      atlas.box = H.room ∧
      Finset.univ.biUnion (fun p => (held.restrictKeys (H.template p).carriers).footprintSupport) = held.footprintSupport := by
  obtain ⟨D, hD, build⟩ := exists_positiveHeldRoomAtlas_of_actual_prefix hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, build⟩ := build M hM hDM
  refine ⟨minimum, hMin, fun scale hScale bound => ?_⟩
  obtain ⟨gap, depth, build⟩ := build scale hScale bound
  refine ⟨gap, depth, ?_⟩
  intro events B compartments mesh fat actualGap held H long hMesh hFat hMGap hGap hDepth hCount hCompartment
  have hInside (p : H.Slot) (j : Fin 3) : B.lower j + (max fat 1 : ℕ) ≤ (H.room p).lower j ∧
      (H.room p).upper j + (max fat 1 : ℕ) ≤ B.upper j := by
    have h := H.nested p j
    have hi := hCompartment (H.owner p) j
    exact ⟨by omega, by omega⟩
  obtain ⟨A, hBox, hExact⟩ := build B 0 mesh fat actualGap H.room H.template held long
    hMesh hFat hMGap hGap hDepth H.covers.le hCount H.clear H.arrayApart H.width H.grid_phase hInside H.apart
  exact ⟨A, hBox, hExact.symm⟩



end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Invoke the exact protected scheduler, reserve the actual fixed bank
and common endpoint grid, and run the positive centre solver once the two
outside inductions have returned their literal data. -/

set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 22500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical

namespace ActualDirectionalMoviePlan

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  (L : ActualDirectionalMoviePlan U R K B0)













theorem compile_with_outside (hP : TwoAxisCondition P)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (phase : Site 3) (hOutside : L.ExecutesOutside phase) :
    ∃ G size : ℕ, U.early.minimum ≤ G ∧ 0 < size ∧ DirectionalFillerAt P M movie U.early.minimum K B0 G size := by
  obtain ⟨bootClear, bootSize, _, _, boot⟩ := U.bottom_bootstrap K B0 L.runExpansion
  let B : RealizedMovieSizing U.early :=
    { L.machine.schedule with
      clearanceFloor := max L.machine.schedule.clearanceFloor bootClear
      sizeFloor := max L.machine.schedule.sizeFloor bootSize }
  apply L.bootstrap_compile
  refine ⟨B, ?_, ?_⟩
  · change L.baseMinimum ≤ L.machine.schedule.basePadding
    rw [L.machine.schedulePadding]
    exact (le_max_left _ _).trans (le_max_right _ _)
  intro clearance size hMin hClear _ hSize ι inst A I hole kind hCard hAmbient hGeom hSep top hTopLo hTopHi
  have hLength : B.length = L.ScheduledLength := L.machine.scheduleClock
  rw [hLength]
  intro S hPad hRec hChron W hExpansion hSide hCount hProtected hZero
  have hMainClear : L.machine.schedule.clearanceFloor ≤ clearance := (le_max_left _ _).trans hClear
  have hMainSize : L.machine.schedule.sizeFloor ≤ size := (le_max_left _ _).trans hSize
  have hProjected (j : Fin 3) : (size : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j := hAmbient (movie.succAbove j)
  have hExp : W.expansion = L.runExpansion := hExpansion.trans L.expansion_eq
  obtain ⟨grid, macroBank, bank, hNested, hWidths⟩ :=
    L.machine.buildGridAndBank (τ := L.BankKey) W phase U.early.minimum B0 clearance
      (le_of_eq ((L.D.sizing R K).bankCount_exact U.early K)) hCard
      (by rw [hExpansion]; exact le_rfl) hGeom
      (fun j => (Int.ofNat_le.mpr (L.machine.ambientBank.trans (L.machine.scheduleAmbient.trans hMainSize))).trans
        (hProjected j))
  obtain ⟨time, center, hc, hh, hL, hLP, hR, hRP, hWidth⟩ :=
    L.machine.clock.clock S.time.lo
  have hR' : -S.outsideStart ≤ -time.right.lower := hR
  have hRP' : -S.outsideStart ≡ -time.right.lower [ZMOD (M : ℤ)] := hRP
  have hBoot := boot W U.scale hExp hCard
    (fun j => (Int.ofNat_le.mpr ((le_max_right _ _).trans hSize)).trans (hAmbient j))
    (fun p hp => (hGeom p hp).weaken U.bottom_minimum le_rfl ((le_max_right _ _).trans hClear))
    (fun _ hp _ hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr ((le_max_right _ _).trans hClear))) hZero
  obtain ⟨native⟩ := L.capNative W ((U.cap.topFloor_bounds.2.1.trans U.cap_top).trans hTopLo)
    (hTopHi.trans_le U.early.top_le) hExp
    (fun j => (Int.ofNat_le.mpr (L.native_ambient.trans hMainSize)).trans (hAmbient j))
    (fun p hp => (hGeom p hp).weaken le_rfl le_rfl (L.native_clearance.trans hMainClear))
    (fun _ hp _ hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr (L.native_clearance.trans hMainClear))) hZero
  have hProtected' : L.RequiredRunReadback W := hProtected
  choose packets hPackets hWidths' _ _ _ _ using hProtected'
  let runs := S.protectedRunClipReadback W (fun c => runTowardCollector (S.band c) S.time.lo)
    packets hPackets (hSide.symm ▸ U.early.runSide_pos) U.runSideBound hWidths'
  let V : L.Prepared W phase clearance size := {
    card_le := hCard
    top_le := hTopLo
    top_lt := hTopHi
    padding := hPad
    recoding := hRec
    expansion := hExpansion
    runSide := hSide
    runCount := hCount
    geom := hGeom
    separated := hSep
    charge := hZero
    clear := hMainClear
    size_le := hMainSize
    ambient := hAmbient
    chronology := hChron
    protectedRun := hProtected
    runClips := runs
    grid := grid
    macroBank := macroBank
    bank := bank
    bank_nested := hNested
    machineWidth := hWidths
    time := time
    center := center
    center_count := hc
    center_height := hh
    center_left := hL
    center_left_phase := hLP
    center_right := hR'
    center_right_phase := hRP'
    center_width := hWidth
    bootstrap := hBoot
    nativeCap := native
    lookahead := fun window =>
      L.lookahead W native window hExp hRec U.bottom_pos (U.cap_top_pos.trans_le (U.cap_top.trans hTopLo))
        U.early.minimum_pos (U.look_top.trans hTopLo) hTopHi.le
        (fun j => (Int.ofNat_le.mpr (L.look_ambient.trans hMainSize)).trans (hAmbient j))
        (fun p hp => (hGeom p hp).weaken le_rfl le_rfl (L.look_clearance.trans hMainClear))
        (fun _ hp _ hq hn => (hSep hp hq hn).lower_gap (Int.ofNat_le.mpr (L.look_clearance.trans hMainClear))) }
  obtain ⟨α, β, JL, JR, ⟨outside⟩⟩ := hOutside W clearance size V
  exact L.machine.finish_from_actualOutside W V.grid V.bank V.time V.center JL JR outside V.runClips
    hP hM U.bottom_period U.stage_period U.stage_pos hCard hExpansion.le
    (fun j => (Int.ofNat_le.mpr (L.machine.scheduleAmbient.trans hMainSize)).trans (hProjected j))
    hMainClear hGeom hSep hZero (max_le U.min_machine (max_le U.min_exterior (L.machine_spine.trans U.min_spine)))
    (max_le U.scale_machine (L.machine_spine.trans U.scale_spine))
    (max_le (U.terminal_cutoff.trans U.terminal_aperture) U.terminal_aperture)
    U.raw_face U.raw_terminal U.aperture_rods U.machine_guard U.aperture_transverse U.machine_needs
    (U.exterior_terminal.trans (le_max_right _ _))
    ((U.exterior_pad.trans (Nat.le_add_right _ _)).trans (le_max_right _ _))
    (U.exterior_le_sourceGuard L.machine.budget) hc hWidth

end ActualDirectionalMoviePlan

theorem ActualDirectionalMovieStartup.uniformFiller_of_actualOutside
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (U : ActualDirectionalMovieStartup P M movie) (hP : TwoAxisCondition P)
    (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)) (phase : Site 3)
    (requests : ℕ → ℕ → ActualDirectionalPlanRequests)
    (outside : ∀ K B0, U.early.minimum ≤ B0 →
      ∀ plan : ActualDirectionalMoviePlan U (requests K B0) K B0, plan.ExecutesOutside phase) :
    HasUniformDirectionalFiller P M movie := by
  refine ⟨U.early.minimum, U.early.minimum_pos, ?_⟩
  intro K B0 hBound
  obtain ⟨plan⟩ := U.choose_actualPlan (requests K B0) K B0
  exact plan.compile_with_outside hP hM phase (outside K B0 hBound plan)

end ContinuousRectangleTilings

end

/-! Keep the actual ordinary room atlas and the cap's fixed initial stock
through each chronological cell. The right state reads its machine phase
from the periodic dual of the inward arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical



namespace CausalOrdinaryArrayState

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} {M : ℕ+} {events : ℕ}
  {room : MovieEndpointTag M events → HalfOpenLatticeBox 3} {reverse : Bool}
  {mesh gap slotsPerBirth arraysPerSlot : ℕ} {cap held born next : ArrayBoundary P movie scale} {k : ℕ}







theorem support_read (X : CausalOrdinaryArrayState room reverse mesh gap slotsPerBirth arraysPerSlot cap k held) :
    held.footprintSupport = cap.footprintSupport ∪ X.ordinary.footprintSupport := by
  unfold ArrayBoundary.footprintSupport
  rw [X.split, Finset.union_biUnion]
  rfl



end CausalOrdinaryArrayState
end ContinuousRectangleTilings.ProjectedArray

end

/-! The chronological cells with actual event tags partition the real
run channels into their two sides. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}





theorem protectedRunSourceRegions_side_cover
    {newExpansion newA newK buffer : ℕ} (direction : Finset (PhysicalMovieEvent ι) → Bool)
    (Q : ∀ r : PhysicalRunIndex I kind,
      ProtectedRunSource P A (B r.val) movie (physicalRunAxis r).val M bottom top newExpansion newA newK buffer
        (S.band (S.assign r)) (direction (S.assign r)))
    (W : ScheduledMovieRealization S) (hPorts : ∀ r, (W.packet r).ports = (Q r).packet.ports) :
    ((Finset.univ : Finset ↥S.forwardEvents).biUnion fun c => S.protectedRunSourceRegion direction Q c.val) ∪
      ((Finset.univ : Finset ↥S.backwardEvents).biUnion fun c => S.protectedRunSourceRegion direction Q c.val) =
      W.runChannels := by
  ext x
  change x ∈ _ ↔ x ∈ (physicalRunInventory I kind).biUnion (fun r => (W.packet r).ports)
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    all_goals
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h
      obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_biUnion.mpr ⟨r, (Finset.mem_filter.mp hr).1, (hPorts r).symm ▸ hx⟩
  · intro h
    obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp h
    have hOwner : S.assign r ∈ S.clusters := by
      rw [← S.order_cover]
      exact List.mem_toFinset.mpr (S.assigned r)
    have hSource : x ∈ S.protectedRunSourceRegion direction Q (S.assign r) :=
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩, hPorts r ▸ hx⟩
    cases he : S.towardCollector (S.assign r)
    · let b : ↥S.backwardEvents := ⟨S.assign r, Finset.mem_filter.mpr ⟨hOwner, he⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hSource⟩)
    · let b : ↥S.forwardEvents := ⟨S.assign r, Finset.mem_filter.mpr ⟨hOwner, he⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hSource⟩)

end ScheduledDirectionalMovie
end ContinuousRectangleTilings

end

/-! Reuse the scheduler's exact run packets on the literal inward event
calendar, with no change to either face or source region. -/
set_option autoImplicit false
set_option maxHeartbeats 8800000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}












theorem InwardRunPackets.cover (pack : InwardRunPackets (W := W) (L := L)) :
    pack.forwardRegion ∪ pack.backwardRegion = W.runChannels :=
  S.protectedRunSourceRegions_side_cover S.towardCollector pack.source W
    (fun r => congrArg (fun p => p.ports) (pack.packet_eq r))

end ContinuousRectangleTilings.ActualDirectionalMoviePlan

end

/-! Combine the genuinely positive two outside histories. Their disjoint
global address ranges bound the total source count, and the actual
tagged run packets give the exact wrapped-hole overlap. -/
set_option autoImplicit false
set_option maxHeartbeats 9800000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  (L : ActualDirectionalMoviePlan U R K B0)





theorem executesOutside_of_actualSides (phase : Site 3)
    (left : ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L)),
      Prepared.producesLeft L V pack)
    (right : ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L)),
      Prepared.producesRight L V pack) :
    L.ExecutesOutside phase := by
  intro ι inst A I B kind top S W clearance size V
  let pack := V.inwardRunPackets
  obtain ⟨α, finiteα, XL, hLeft⟩ := left V pack
  obtain ⟨β, finiteβ, XR, hRight⟩ := right V pack
  letI : Fintype α := finiteα
  letI : Fintype β := finiteβ
  have hApart (p : α) (q : β) : XL.address p ≠ XR.address q := by
    obtain ⟨x, hX⟩ := hLeft p
    obtain ⟨y, hY⟩ := hRight q
    rw [hX, hY]
    exact Sum.inl_ne_inr
  let e : (α ⊕ β) ↪ L.BankKey := ⟨Sum.elim XL.address XR.address, by
    rintro (p | p) (q | q) h
    · exact congrArg Sum.inl (XL.address.injective h)
    · exact (hApart p q h).elim
    · exact (hApart q p h.symm).elim
    · exact congrArg Sum.inr (XR.address.injective h)⟩
  have hCount := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_sum, (L.D.sizing R K).bankCount_exact U.early K] at hCount
  exact ⟨α, β, Finset.univ, Finset.univ,
    ⟨W.actualOutsideMachineData_of_sides V.grid V.bank V.time V.center XL XR hApart hCount pack.cover⟩⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan

end

/-! Choose the actual held-room compilers and read their gap and depth
requirements at the exact carrier counts used by the shared movie. -/

set_option autoImplicit false
set_option maxHeartbeats 19500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags
open scoped Classical









theorem TwoAxisCondition.exists_actualDirectionalWithHeldSolvers_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4)
    (registryMinimum bankMinimum bridgeMinimum : ℕ) :
    ∃ D : ℕ, 0 < D ∧
      ∀ (M : ℕ+) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
      ∃ U : ActualDirectionalMovieStartup P M movie,
        U.registryMinimum = registryMinimum ∧ U.bankMinimum = bankMinimum ∧ U.bridgeMinimum = bridgeMinimum ∧
        Nonempty (ActualDirectionalHeldSolvers P M movie U.scale) := by
  obtain ⟨dU, hdU, start⟩ := hP.exists_actualDirectionalMovieStartup_withPrerequisites_four movie
  obtain ⟨dO, _, ordinary⟩ := exists_positiveCausalHoldingRoomAtlas_three hP movie
  obtain ⟨dC, _, cap⟩ := exists_actualCapHeldAtlas_four hP movie
  let D := dU + dO + dC + bankMinimum
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro M hM hDM
  dsimp only [D] at hDM
  obtain ⟨minimumOrdinary, _, ordinary⟩ := ordinary M hM (by omega)
  obtain ⟨minimumCap, _, cap⟩ := cap M hM (by omega)
  let need : ActualDirectionalEarlyPrerequisites :=
    ⟨registryMinimum, bankMinimum, bridgeMinimum, max minimumOrdinary minimumCap⟩
  have hBank : bankMinimum ≤ (M : ℕ) := by omega
  obtain ⟨U, hr, hb, hh, hScale⟩ := start M hM (by omega) need hBank
  have holdOrdinary (bound : ℕ) : ∃ neededGap depth,
      ActualOrdinaryHeldAtlasAt P M movie U.scale bound neededGap depth :=
    ordinary U.scale ((le_max_left _ _).trans hScale) bound
  choose ordinaryGap ordinaryDepth ordinary using holdOrdinary
  obtain ⟨capGap, capDepth, cap⟩ := cap U.scale ((le_max_right _ _).trans hScale)
  exact ⟨U, hr, hb, hh, ⟨⟨ordinaryGap, ordinaryDepth, capGap, capDepth, ordinary, cap⟩⟩⟩

end ContinuousRectangleTilings

end

/-! Retiming moves each inlet to its literal collector cell. Both the cap
and subsequent parked outlets preserve their positive earlier prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings.StraightMovieBridge

open scoped Classical



theorem RightOutsideRetiming.of_positive
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {transverse : ℕ}
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (transverse : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells)
    {start finish : ℤ} (C : LiteralMovieChronology start finish M) (edge : ℤ)
    (hCount : C.count = 3 * (M : ℕ)) (hRight : edge ≤ -finish) (hPhase : edge ≡ -finish [ZMOD (M : ℤ)]) :
    RightOutsideRetiming P M movie C edge transverse := by
  intro α old hEdge hWide hWidths
  obtain ⟨Y, hY, hTerminal⟩ :=
    outsideFamilyCollectorSlots_of_positive tile old edge hEdge C false hCount hRight hPhase hWide hWidths
  refine ⟨Y, hY, ?_⟩
  intro p
  let R := fun q => (Y q).reflect 0
  let k := actualCollectorEmit R p
  have hk : k < C.count := hCount.symm ▸ (collectorPhaseIndex M _).isLt
  have h := hTerminal p
  have hCast := (C.cell k).width_cast
  have hLeft := (C.cell_bounds hk).1
  refine ⟨h.1, h.2, ?_⟩
  change start ≤ (R p).outgoing.start
  have hCut : (R p).outgoing.start + ((R p).outgoing.width : ℤ) = (C.cell k).upper := h.1
  have hWidth : ((R p).outgoing.width : ℤ) ≤ ((C.cell k).width : ℤ) := Int.ofNat_le.mpr h.2
  omega

theorem LeftOutsideRetiming.of_positive
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {transverse shortWidth : ℕ}
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (transverse : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
        FiniteRegionTiling P X.cells)
    {start finish : ℤ} (C : LiteralMovieChronology start finish M) (edge : ℤ)
    (hCount : C.count = 3 * (M : ℕ)) (hLeft : edge ≤ start) (hWidth : transverse ≤ shortWidth) :
    LeftOutsideRetiming P M movie C edge shortWidth := by
  intro α old hEdge hPhase hWide hWidths
  obtain ⟨Y, hY, hTerminal⟩ := outsideFamilyCollectorSlots_of_positive tile old edge hEdge C true
    hCount hLeft hPhase (fun p j hj => (Int.ofNat_le.mpr hWidth).trans (hWide p j hj)) hWidths
  exact ⟨Y, (fun p => ⟨(hY p).1, (hY p).2.1, (hY p).2.2.1, (hY p).2.2.2.1⟩), hTerminal⟩

end ContinuousRectangleTilings.StraightMovieBridge

end

/-! The two outer histories use the same genuine bridge solver and the
actual centre chronology supplied by the prepared movie. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray StraightMovieBridge

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

theorem leftRetiming
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (U.bridgeMinimum : ℤ) ≤
        X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) :
    LeftOutsideRetiming P M movie V.center S.time.lo (max U.cutoff U.machine.terminalWidth) :=
  LeftOutsideRetiming.of_positive tile V.center S.time.lo V.center_count V.center_left
    (U.bridge_terminal.trans (le_max_right _ _))

theorem rightRetiming
    (tile : ∀ X : StraightMovieBridge M movie,
      (∀ j ≠ X.outgoing.normal, (U.bridgeMinimum : ℤ) ≤
        X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) :
    RightOutsideRetiming P M movie V.center (-S.outsideStart) (max U.cutoff U.machine.terminalWidth) := by
  refine RightOutsideRetiming.of_positive (P := P) (movie := movie) (transverse := max U.cutoff U.machine.terminalWidth)
    ?_ V.center (-S.outsideStart) V.center_count V.center_right V.center_right_phase
  intro X hWide
  have h := Int.ofNat_le.mpr (U.bridge_terminal.trans (le_max_right U.cutoff _))
  exact tile X (fun j hj => h.trans (hWide j hj))



end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Run the ordinary forward schedule with the selected count-first atlas
solvers and collect its actual positive left half. -/
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization RectilinearNetworkSkeleton
open scoped Classical

theorem exists_compilesForwardAtlases_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ bankMinimum : ℕ, 0 < bankMinimum ∧
    bankMinimum = (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      (L : ActualDirectionalMoviePlan U R K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W 0 clearance size),
    bankMinimum = U.bankMinimum →
    ActualOrdinaryHeldAtlasAt P M movie U.scale L.D.ordinary.arrayBound
      (R.ordinaryHeldGap L.D.ordinary.arrayBound) (R.ordinaryHeldDepth L.D.ordinary.arrayBound) →
    V.CompilesForwardAtlases := by
  let select := PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie
  let bankMinimum := select.choose
  have makeBank := select.choose_spec.2
  refine ⟨bankMinimum, select.choose_spec.1, rfl, ?_⟩
  intro M hM U R K B0 L ι _ A I B kind top S W clearance size V hBankEq makeHeld k held H prior X
  let base := projectedLatticeBox A movie
  have hChartPos : 0 < L.ordinary.chartFat := M.pos.trans_le ((Nat.le_add_left _ _).trans L.ordinary.hChartWall)
  have hMeshPos : 0 < L.ordinary.mesh := hChartPos.trans_le L.ordinary.hMeshChart
  have hMeshM : (M : ℕ) ∣ L.ordinary.mesh := L.ordinary.hMeshM
  have hBankMesh := hMeshM.trans L.bank_period_ordinary
  have hBankBounds := ActualMachineGridBankScalars.choose_bank_bounds M L.bankMesh U.machine L.machine.collars L.rooms B0
    L.machine.width L.machine.depth L.machine.exteriorFat L.machine.exteriorClearance L.machine.budget.numerics.sourceGuard
    L.machine.budget.numerics.ambientMinimum
  rw [← L.machine.spatial_eq] at hBankBounds
  have hBankPeriod := hBankMesh.trans hBankBounds.1
  have hMargin : 0 < L.machine.spatial.bankMargin := by have h := L.cap_bank_margin; omega
  have hGap : 0 < L.rooms.laneGap := L.capSourceGap.trans_le L.cap_local_gap
  have hAmbient (j : Fin 3) : (bankMinimum : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr (hBankEq.symm ▸ L.bank_minimum_ambient.trans (L.machine.scheduleAmbient.trans V.size_le))).trans
      (V.ambient (movie.succAbove j))
  have hBankFloor : bankMinimum ≤ stockRodMinimum U U.bankMinimum := hBankEq.symm ▸ le_max_left _ _
  have hClearFloor : bankMinimum ≤ stockRodClearance U U.bankMinimum := hBankEq.symm ▸ le_max_left _ _
  obtain ⟨occupied, hEach, hRead, hUnion, bank, hBank⟩ := makeBank M hM V.localBank L.machine.spatial.slack
    (L.sourceStock U.bankMinimum base) prior X L.ordinary.mesh L.ordinary.chartFat (stockRodMinimum U U.bankMinimum)
    U.machine.rawBound (stockRodClearance U U.bankMinimum) L.bank_period_ordinary (fun _ => Int.ModEq.refl _)
    (by simpa only [← hBankEq] using L.bank_minimum_side) (by simpa only [← hBankEq] using L.bank_minimum_slack)
    L.bank_fat_margin hMargin hGap
    hBankPeriod hAmbient hBankFloor hClearFloor (fun p => (X.source p).rod)
  have hOuter : (max L.ordinary.chartFat 1 : ℕ) ≤ L.machine.spatial.outerMargin := by
    have h := L.ordinary_inset
    unfold OrdinaryLateScalars.inset gridPitch at h
    have h' := Int.natCast_pos.mpr hMeshPos
    exact Int.ofNat_le.mp (by omega)
  have hRoom (t : MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K)) (j : Fin 3) :
      base.lower j + (max L.ordinary.chartFat 1 : ℕ) ≤ (V.grid.room t).lower j ∧
      (V.grid.room t).upper j + (max L.ordinary.chartFat 1 : ℕ) ≤ base.upper j := by
    dsimp only [base]
    have h := V.grid.wall j
    have hm := Int.ofNat_le.mpr hOuter
    have hr := V.grid.roomNested t j
    constructor <;> omega
  obtain ⟨stored, hStored, hStore⟩ := makeHeld base V.grid.room L.ordinary.mesh L.ordinary.chartFat
    L.ordinary.arrayGap H.ordinary H.catalogue (fun _ => 0) hMeshPos L.ordinary.hMeshChart hMeshM
    L.held_ordinary_gap L.held_ordinary_depth H.arrays hRoom
  refine ⟨⟨occupied, hEach, hRead, hUnion, bank, hBank, stored.weakenWidth L.held_ordinary_width, hStored, ?_⟩⟩
  rw [H.support_read]
  simpa [ForwardHeldActual, ArrayBoundary.footprintSupport, ArrayBoundary.empty] using hStore

theorem exists_producesLeft_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ registryMinimum bankMinimum : ℕ, 0 < registryMinimum ∧ 0 < bankMinimum ∧
    registryMinimum = (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose ∧
    bankMinimum = (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
      (L : ActualDirectionalMoviePlan U R K B0)
      {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
        (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
      {W : ScheduledMovieRealization S} {clearance size : ℕ}
      (V : L.Prepared W 0 clearance size) (pack : InwardRunPackets (W := W) (L := L)),
    registryMinimum = U.registryMinimum → bankMinimum = U.bankMinimum →
    ActualOrdinaryHeldAtlasAt P M movie U.scale L.D.ordinary.arrayBound
      (R.ordinaryHeldGap L.D.ordinary.arrayBound) (R.ordinaryHeldDepth L.D.ordinary.arrayBound) →
    (∀ X : StraightMovieBridge M movie, (∀ j, j ≠ X.outgoing.normal →
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells) →
    Prepared.producesLeft L V pack := by
  obtain ⟨registryMinimum, hRegistry, hRegistryEq, compileCells⟩ := exists_forwardOrdinaryCellBuilder_four hP movie
  obtain ⟨bankMinimum, hBank, hBankEq, compileAtlases⟩ := exists_compilesForwardAtlases_four hP movie
  refine ⟨registryMinimum, bankMinimum, hRegistry, hBank, hRegistryEq, hBankEq, ?_⟩
  intro M hM U R K B0 L ι _ A I B kind top S W clearance size V pack hReg hBank makeHeld bridge
  have hCells := compileCells M hM L V pack hReg (compileAtlases M hM L V hBank makeHeld) bridge
    U.cap_terminal_port L.ordinary_array_native_gap
  exact V.producesLeft_of_forwardOrdinaryCells pack hP hM (L.sourceStock U.bankMinimum (projectedLatticeBox A movie))
    (fun _ => L.sourceStock_for_machine) ((le_max_right _ _).trans ((le_max_right _ _).trans L.bank_stock_margin))
    (V.leftRetiming bridge) hCells

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Select the actual cap window. A separated cap starts at slot zero;
an attached cap consumes the first backwards event on the same clock. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization StraightMovieBridge
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size) (pack : InwardRunPackets (W := W) (L := L))



theorem producesRight_of_capBranches
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (tile : ∀ X : StraightMovieBridge M movie, (∀ j ≠ X.outgoing.normal,
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells)
    (attached : AttachedCapProgramBuilder V pack)
    (ordinary : ∀ {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count}
      {α : Type} [Fintype α] (Z : V.RightCapProgram pack F n hn α), BackwardOrdinaryCellBuilder Z) :
    Prepared.producesRight L V pack := by
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hMargin : U.machine.clearance ≤ L.machine.spatial.bankMargin :=
    (le_max_right _ _).trans ((le_max_right _ _).trans L.bank_stock_margin)
  obtain ⟨F⟩ := S.exists_backwardEventChronology hLength
  obtain ⟨T⟩ := S.exists_upperCapRecodingWindow
  rcases T.location with ⟨hFace, hLocation⟩ | ⟨c, hc, _, hDir, hWindow, hEarlier⟩
  · obtain ⟨E⟩ := V.exists_capEmission T none
    obtain ⟨cap⟩ := V.exists_standaloneCap hM E hFace hLocation
    let Z := cap.rightProgram pack F hP hM L.ordinary_cap_array_gap
    exact producesRight_of_backwardOrdinaryCells Z hP hM hMargin (V.rightRetiming tile) (ordinary Z)
  · have hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower := by
      intro d hd hne
      have h := hEarlier d hd hne
      have hn := Int.natCast_nonneg S.recodingHeight
      omega
    obtain ⟨hFirst, hTag, hStart, hCut, hEmit⟩ := T.attached_first_backward_timing F hLength c hc hDir hWindow hLast
    obtain ⟨α, finite, ⟨Z⟩⟩ := attached F T c hc hDir hWindow hEarlier hFirst hTag hStart hCut hEmit
    letI : Fintype α := finite
    exact producesRight_of_backwardOrdinaryCells Z hP hM hMargin (V.rightRetiming tile) (ordinary Z)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Choose all palette-only thresholds before selecting the period. The
same held-room, prior-bank and bridge solvers are used throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 17000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray



theorem TwoAxisCondition.hasContinuousTiling_four_of_preparedRight {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (hV : VolumeGCDOne P)
    (right : hP.CompilesPreparedRight (3 : Fin 4)) : HasContinuousTiling P := by
  let movie : Fin 4 := 3
  obtain ⟨registry, bank, _, _, hReg, hBank, left⟩ :=
    ActualDirectionalMoviePlan.Prepared.exists_producesLeft_four hP movie
  obtain ⟨bridge, _, tile⟩ := StraightMovieBridge.exists_uniform_positive hP movie
  let rawThreshold := (exists_rawCapOrdinaryAtlas_four hP movie).choose
  obtain ⟨threshold, _, start⟩ :=
    hP.exists_actualDirectionalWithHeldSolvers_four movie registry bank (max bridge rawThreshold)
  refine hasContinuousTiling_four_of_largePeriodDirectionalFillers hV hP (max threshold rawThreshold) ?_
  intro M hM hLarge
  obtain ⟨U, hr, hb, hh, ⟨solver⟩⟩ := start M hM ((le_max_left _ _).trans hLarge)
  have hEarly : rawThreshold ≤ U.bridgeMinimum := hh.symm ▸ le_max_right bridge rawThreshold
  have hPeriod : rawThreshold ≤ (M : ℕ) := (le_max_right _ _).trans hLarge
  have hTile (X : StraightMovieBridge M movie) (hWide : ∀ j ≠ X.outgoing.normal,
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) :
      FiniteRegionTiling P X.cells :=
    tile M hM X (fun j hj => (Int.ofNat_le.mpr (hh.symm ▸ le_max_left bridge rawThreshold)).trans (hWide j hj))
  refine U.uniformFiller_of_actualOutside hP hM 0 (fun _ _ => solver.requests) ?_
  intro K B0 hB0 L
  apply L.executesOutside_of_actualSides 0
  · intro ι inst A I B kind top S W clearance size V pack
    exact left M hM L V pack hr.symm hb.symm (solver.ordinary L.D.ordinary.arrayBound) hTile
  · exact right M hM U solver (hReg.symm.trans hr.symm) (hBank.symm.trans hb.symm) hEarly hPeriod hTile hB0 L

end ContinuousRectangleTilings

end

/-! With ordinary stages compiled on both sides, the only separate
initial stage is the attached cap, which consumes the first right cell. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open ActualDirectionalMoviePlan



theorem TwoAxisCondition.compilesPreparedRight_of_attachedCaps {P : Finset (Box 4)}
    {hP : TwoAxisCondition P} {movie : Fin 4} (attached : hP.CompilesPreparedAttachedCaps movie) :
    hP.CompilesPreparedRight movie := by
  intro M hM U solver hRegistry hBank hCut hPeriod tile K B0 hBound L ι inst A I B kind top S W clearance size V pack
  exact V.producesRight_of_capBranches pack hP hM tile
    (attached M hM U solver hRegistry hBank hCut hPeriod tile hBound L V pack)
    (fun Z => Prepared.backwardOrdinaryCellBuilder_of_actualStock Z hP hM hRegistry.symm hBank.symm tile)

end ContinuousRectangleTilings

end

/-! The prepared proof reduces the last cap to a positive emitter with
the actual raw outlets and their verified transverse clearances. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open ActualDirectionalMoviePlan

theorem TwoAxisCondition.hasContinuousTiling_four_of_wideCapEmission
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (hV : VolumeGCDOne P)
    (emit :
      ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
        (U : ActualDirectionalMovieStartup P M (3 : Fin 4))
        (solver : ActualDirectionalHeldSolvers P M (3 : Fin 4) U.scale),
      (exists_rawCapOrdinaryAtlas_four hP (3 : Fin 4)).choose ≤ U.bridgeMinimum →
      (exists_rawCapOrdinaryAtlas_four hP (3 : Fin 4)).choose ≤ (M : ℕ) →
      ∀ {K B0 : ℕ}, U.early.minimum ≤ B0 →
      ∀ (L : ActualDirectionalMoviePlan U solver.requests K B0)
        {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
        {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind (3 : Fin 4)} {top : ℕ}
        {S : ScheduledDirectionalMovie P A I B (3 : Fin 4) M kind U.floor.bottom top L.ScheduledLength
          (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
          U.early.oldSide U.early.oldCount}
        {W : ScheduledMovieRealization S} {clearance size : ℕ} (V : L.Prepared W 0 clearance size),
        V.CompilesAttachedWideEmission (exists_rawCapOrdinaryAtlas_four hP (3 : Fin 4)).choose) :
    HasContinuousTiling P := by
  apply hP.hasContinuousTiling_four_of_preparedRight hV
  apply TwoAxisCondition.compilesPreparedRight_of_attachedCaps
  intro M hM U solver hRegistry hBank hCut hPeriod _ K B0 hBound L ι inst A I B kind top S W clearance size V pack
  exact V.attachedCapProgramBuilder_of_wideEmission pack hP hM hRegistry hBank hPeriod L.cap_held_atlas_gap
    (emit M hM U solver hCut hPeriod hBound L V)

end ContinuousRectangleTilings

end

/-! Package the actual outward cap and its late raw clearance for the
ordinary birth adjacent to the top cap. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)







theorem PositiveOutwardCap.toEmission {T : UpperCapRecodingWindow S}
    {attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K))}
    (F : V.PositiveOutwardCap T attached) :
    ∃ E : V.CapEmission T attached, Nonempty (V.CapRawClearance E) := by
  let G := V.grid.appendObstacles I (fun p => projectedLatticeBox (B p) movie) (fun p hp => by
    apply HalfOpenLatticeBox.SeparatedBy.symm
    apply (V.grid.originalAvoid p hp).symm.mono_endpoints
    intro j
    have hn := W.original_nested_physicalBox p (fun i => ((V.geom p hp).nested i).2.1) (movie.succAbove j)
    exact ⟨hn.1, hn.2.2⟩)
  obtain ⟨Z, hMachine, hArray, hFar, key, hKey⟩ := F.look.machineOutput_of_positiveOutward G F.array F.ports
    L.machine.sidePos F.array_count F.array_height F.array_nested F.array_inset F.array_inside F.physical_inside
    F.array_physical F.port_width (fun _ _ h => (F.port_pair h).lower_gap (le_max_left _ _))
    F.active_clear F.no_outlet_clear F.transverse F.normal L.farCap F.source_inside F.tile
  let E : V.CapEmission T attached := {
    look := F.look
    output := Z
    machine := hMachine
    positive := Nat.zero_lt_of_lt (key.symm ⟨0, F.positive⟩).isLt
    held := by rw [hArray]; exact F.array_nested
    heldPair := by rw [hArray]; exact F.array_pair
    sourceHeld := by
      intro p q hq
      rw [(hKey p).1, hArray] at ⊢
      exact F.source_held (key p) q (hArray ▸ hq)
    sourceBank := fun p j => by
      rw [(hKey p).1]
      exact (F.source_bank (key p) j).lower_gap (by positivity)
    sourceEvent := fun p event he r => by
      rw [(hKey p).1]
      exact F.source_event (key p) event he r
    sourceFar := hFar }
  refine ⟨E, ⟨{ helper := F.helper ∘ key, helper_clear := ?_, pair := ?_, bank := ?_ }⟩⟩
  · intro p
    change 4 * (L.ordinary.mesh : ℤ) ≤ (Z.ports.footprint p).lower (F.helper (key p)) - (projectedLatticeBox A movie).lower (F.helper (key p)) ∧
      4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper (F.helper (key p)) - (Z.ports.footprint p).upper (F.helper (key p))
    rw [(hKey p).1]
    exact F.helper_clear (key p)
  · intro p q h
    change (Z.ports.footprint p).SeparatedBy (Z.ports.footprint q) (1 + 8 * (L.ordinary.mesh : ℤ))
    rw [(hKey p).1, (hKey q).1]
    exact (F.port_pair (key.injective.ne h)).lower_gap (le_max_right _ _)
  · intro p j
    change (Z.ports.footprint p).SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ))
    rw [(hKey p).1]
    exact F.source_bank (key p) j

theorem CapEmission.sourceRawRod {T : UpperCapRecodingWindow S}
    {attached : Option (Fin (ActualOutsideMovieScalars.eventSlots K))}
    (E : V.CapEmission T attached) {cutoff : ℕ} (hCutoff : cutoff ≤ U.bridgeMinimum) (p : E.Key) :
    StationaryUnaryRod (projectedLatticeBox A movie) (E.source p) cutoff U.machine.rawBound cutoff := by
  have hAp := hCutoff.trans (U.bridge_terminal.trans U.terminal_cap_aperture)
  have hPad : U.cap.aperture ≤ U.cap.capPad := (le_max_left _ _).trans U.cap_recoding_pad
  have hTime : (M : ℕ) ≤ U.cap.capPad := (Nat.le_add_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans U.cap_recoding_pad))
  obtain ⟨hNest, hWidths, _, hBound, hTransverse, hNormal, hNonspanning, _⟩ :=
    E.output.oriented_parking_geometry cutoff 0 U.machine.rawBound cutoff 0 0 hAp (Nat.zero_le _)
      U.raw_cap (hAp.trans hPad) (by simpa using hTime) (hAp.trans hPad)
      (Int.ofNat_le.mpr (hCutoff.trans U.bridge_cap_guard)) (Int.natCast_nonneg _)
      (U.cap_aperture_pos.trans_le hPad)
  exact ⟨hNest p, hWidths p, fun j hj => (hBound p j hj).2, hTransverse p, hNormal p, hNonspanning p⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Read the checked wide cap geometry in the exact source indexing
required by the attached ordinary birth and mixed parking stage. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  (V : L.Prepared W 0 clearance size)

theorem PositiveOutwardCap.toAttachedWideEmission {T : UpperCapRecodingWindow S} {rawMinimum : ℕ}
    (F : V.PositiveOutwardCap T (some (firstAttachedIndex K))) (hMin : rawMinimum ≤ U.bridgeMinimum) :
    Nonempty (V.AttachedWideEmission T rawMinimum) := by
  obtain ⟨E, ⟨G⟩⟩ := F.toEmission V
  exact ⟨⟨E, G.helper, E.sourceRawRod V hMin, G.helper_clear, G.pair, G.bank⟩⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

end

/-! Select the positive attached cap in the same right-hand index used
by the actual backward chronology, then close four-dimensional sufficiency. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray ActualDirectionalMoviePlan

theorem TwoAxisCondition.hasContinuousTiling_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (hV : VolumeGCDOne P) :
    HasContinuousTiling P := by
  apply hP.hasContinuousTiling_four_of_wideCapEmission hV
  intro M _ U solver hCut _ K B0 _ L ι inst A I B kind top S W clearance size V
  intro T _ _ _ _ _ _
  obtain ⟨F⟩ := V.exists_positiveAttachedOutwardCap T (Prepared.firstAttachedIndex K)
  exact Prepared.PositiveOutwardCap.toAttachedWideEmission V F hCut

end ContinuousRectangleTilings

end

set_option autoImplicit false

open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.classification_p2mProof_984a15dd9b11
    (d : ℕ) (hd_min : 1 ≤ d) (hd_max : d ≤ 4)
    (palette : Finset (Box d)) (hpalette : palette.Nonempty) :
    HasContinuousTiling palette ↔ VolumeGCDOne palette ∧ TwoAxisCondition palette := by
  apply classification_of_four_dimensional_sufficiency _ d hd_min hd_max palette hpalette
  intro Q _ hVolume hTwoAxis
  exact hTwoAxis.hasContinuousTiling_four hVolume

theorem solution : type_of% @ContinuousRectangleTilings.classification_p2mProof_984a15dd9b11 := @ContinuousRectangleTilings.classification_p2mProof_984a15dd9b11
