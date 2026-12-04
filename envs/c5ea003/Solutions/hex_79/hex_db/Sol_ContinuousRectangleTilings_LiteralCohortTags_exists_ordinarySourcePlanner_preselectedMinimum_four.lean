-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.exists_ordinarySourcePlanner_preselectedMinimum_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:34:44.448221+00:00
-- url     : https://prove2.me/submissions/c79428ea-d013-49c5-8488-e9c082bfee4d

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_4b.hex_29.Def_RectangleTilingsScheduledEventEndpointRooms
import Definitions.hex_69.hex_b2.Def_RectangleTilingsOrdinaryScalarPlanner
import Definitions.hex_81.hex_0e.Def_RectangleTilingsOrdinarySourcePlanner
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_df.hex_48.Def_RectangleTilingsWallEventSourceOrder
import Definitions.hex_44.hex_4e.Def_RectangleTilingsShoulderedScheduledOrdinaryWallEvent
import Definitions.hex_f8.hex_43.Def_RectangleTilingsShoulderedUniformWallActualGuardedEvent
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_0e.hex_be.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_uniformShoulderedScheduledOrdinaryWallEvent_sourceCountsFirst_four

/-! The ordinary output and native receiver windows have separate counts
and periods. Choose one actual late mesh that bounds both. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton

theorem projectedOutletWindowWidth_mono_count (M scale gap : ℕ) :
    Monotone (fun k => projectedOutletWindowWidth M scale k gap) := by
  intro a b h
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _





end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Permit a further mesh floor fixed by the chosen literal array gap. -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton
theorem exists_scheduledOrdinaryEvent_lateScales_withExtraMesh
    (M period : ℕ+) (scale fineT reserve nodeAperture collarMargin nativeFat qFat qClear receiverClear
      KH regularFat regularClear nativeGap nativeDepth arrayBound actualArrayGap stationaryMinimum stationaryGuard : ℕ)
    (guard : ℤ) (periodicFat : ℕ) (need : ℕ → Fin 3 → ℕ) (extra : ℕ → ℕ)
    (hEnlarge : ∀ requested : ℕ, ∃ e : ℕ, requested ≤ wideNativeGridScale fineT e ∧
      (period : ℕ) ∣ wideNativeGridScale fineT e ∧ (M : ℕ) ∣ wideNativeGridScale fineT e) :
    ∃ packetGap receiverDepth chartFat arrayGap enlargement clear slack collarReserve landingDepth margin minimumLead : ℕ,
    let mesh := wideNativeGridScale fineT enlargement
    let required := ((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale KH packetGap
    let inset := (chartFat : ℤ) + gridPitch mesh
    qClear ≤ packetGap ∧ receiverClear ≤ packetGap ∧ scale * (M : ℕ) + packetGap ≤ receiverDepth ∧
    qFat ≤ chartFat ∧ receiverDepth ≤ chartFat ∧ required < chartFat ∧ 4 * reserve + (M : ℕ) ≤ chartFat ∧ reserve < chartFat ∧
    regularClear + 2 * reserve ≤ arrayGap ∧ actualArrayGap ≤ arrayGap ∧
    (M : ℕ) ∣ mesh ∧ (period : ℕ) ∣ mesh ∧
    chartFat ≤ mesh ∧ stationaryMinimum ≤ mesh ∧ extra arrayGap ≤ mesh ∧ 2 * chartFat + (M : ℕ) ≤ mesh ∧
    regularFat + 2 * reserve ≤ mesh ∧ footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh ∧
    (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤ mesh ∧
    guard ≤ (clear : ℤ) ∧ stationaryGuard ≤ clear ∧ collarMargin ≤ slack ∧ nativeFat + 2 * reserve ≤ slack ∧
    guard ≤ (slack : ℤ) ∧
    (∀ j, max stationaryGuard (max periodicFat (need clear j)) +
      endpointAvoidanceWidth 24 M nodeAperture + (nodeAperture + slack) ≤ collarReserve) ∧
    required < margin ∧ scale * (M : ℕ) + packetGap ≤ landingDepth ∧ margin ≤ landingDepth ∧
    mesh ≤ margin ∧ scale * (period : ℕ) + nativeGap + 2 * reserve ≤ landingDepth ∧
    chartFat ≤ margin ∧ margin ≤ collarReserve ∧ inset + mesh ≤ (collarReserve : ℤ) ∧
    max mesh (nativeDepth + 2 * reserve) ≤ minimumLead ∧ inset ≤ (minimumLead : ℤ) := by
  let packetGap := max qClear receiverClear
  let receiverDepth := scale * (M : ℕ) + packetGap
  let required := ((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale KH packetGap
  let chartFat := qFat + receiverDepth + required + 4 * reserve + (M : ℕ) + 1
  let arrayGap := max (regularClear + 2 * reserve) actualArrayGap
  let nativeWindow := projectedOutletWindowWidth period scale KH nativeGap + 2 * reserve
  let request := 2 * chartFat + (M : ℕ) + stationaryMinimum + regularFat + 2 * reserve +
    footprintPackingWidth (M : ℕ) scale arrayGap arrayBound + nativeWindow + extra arrayGap
  obtain ⟨e, hMesh, hMP, hMM⟩ := hEnlarge request
  let mesh := wideNativeGridScale fineT e
  let clear := max guard.toNat stationaryGuard
  let slack := collarMargin + nativeFat + 2 * reserve + clear
  let each (j : Fin 3) := max stationaryGuard (max periodicFat (need clear j)) +
    endpointAvoidanceWidth 24 M nodeAperture + (nodeAperture + slack)
  let collarReserve := (Finset.univ : Finset (Fin 3)).sup each + chartFat + 5 * mesh
  let landingDepth := mesh + receiverDepth + (scale * (period : ℕ) + nativeGap + 2 * reserve)
  let minimumLead := mesh + nativeDepth + 2 * reserve + chartFat + 4 * mesh
  have hClear : guard ≤ (clear : ℤ) := by
    dsimp [clear]
    omega
  have hMarginBudget (j : Fin 3) : each j ≤ collarReserve :=
    (Finset.le_sup (f := each) (Finset.mem_univ j)).trans (by dsimp [collarReserve]; omega)
  have h := hMesh
  change request ≤ mesh at h
  dsimp only [request, chartFat, receiverDepth, nativeWindow] at h
  refine ⟨packetGap, receiverDepth, chartFat, arrayGap, e, clear, slack, collarReserve, landingDepth, mesh, minimumLead,
    le_max_left _ _, le_max_right _ _, le_rfl, ?_, ?_, ?_, ?_, ?_, le_max_left _ _, le_max_right _ _,
    hMM, hMP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hClear, le_max_right _ _, ?_, ?_, ?_, hMarginBudget,
    ?_, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [chartFat, receiverDepth, landingDepth, collarReserve, minimumLead, slack, gridPitch]
    push_cast
    omega

theorem exists_scheduledOrdinaryEvent_distinctOutletLateScales_withExtraMesh
    (M period : ℕ+) (scale fineT reserve nodeAperture collarMargin nativeFat qFat qClear receiverClear
      K KH regularFat regularClear nativeGap nativeDepth arrayBound actualArrayGap stationaryMinimum stationaryGuard : ℕ)
    (guard : ℤ) (periodicFat : ℕ) (need : ℕ → Fin 3 → ℕ) (extra : ℕ → ℕ)
    (hEnlarge : ∀ requested : ℕ, ∃ e : ℕ, requested ≤ wideNativeGridScale fineT e ∧
      (period : ℕ) ∣ wideNativeGridScale fineT e ∧ (M : ℕ) ∣ wideNativeGridScale fineT e) :
    ∃ packetGap receiverDepth chartFat arrayGap enlargement clear slack collarReserve landingDepth margin minimumLead : ℕ,
    let mesh := wideNativeGridScale fineT enlargement
    let required := ((32 * 32) ^ 3 + 54) * projectedOutletWindowWidth M scale K packetGap
    let inset := (chartFat : ℤ) + gridPitch mesh
    qClear ≤ packetGap ∧ receiverClear ≤ packetGap ∧ scale * (M : ℕ) + packetGap ≤ receiverDepth ∧
    qFat ≤ chartFat ∧ receiverDepth ≤ chartFat ∧ required < chartFat ∧ 4 * reserve + (M : ℕ) ≤ chartFat ∧ reserve < chartFat ∧
    regularClear + 2 * reserve ≤ arrayGap ∧ actualArrayGap ≤ arrayGap ∧
    (M : ℕ) ∣ mesh ∧ (period : ℕ) ∣ mesh ∧
    chartFat ≤ mesh ∧ stationaryMinimum ≤ mesh ∧ extra arrayGap ≤ mesh ∧ 2 * chartFat + (M : ℕ) ≤ mesh ∧
    regularFat + 2 * reserve ≤ mesh ∧ footprintPackingWidth (M : ℕ) scale arrayGap arrayBound ≤ mesh ∧
    (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤ mesh ∧
    guard ≤ (clear : ℤ) ∧ stationaryGuard ≤ clear ∧ collarMargin ≤ slack ∧ nativeFat + 2 * reserve ≤ slack ∧
    guard ≤ (slack : ℤ) ∧
    (∀ j, max stationaryGuard (max periodicFat (need clear j)) +
      endpointAvoidanceWidth 24 M nodeAperture + (nodeAperture + slack) ≤ collarReserve) ∧
    required < margin ∧ scale * (M : ℕ) + packetGap ≤ landingDepth ∧ margin ≤ landingDepth ∧
    mesh ≤ margin ∧ scale * (period : ℕ) + nativeGap + 2 * reserve ≤ landingDepth ∧
    chartFat ≤ margin ∧ margin ≤ collarReserve ∧ inset + mesh ≤ (collarReserve : ℤ) ∧
    max mesh (nativeDepth + 2 * reserve) ≤ minimumLead ∧ inset ≤ (minimumLead : ℤ) := by
  obtain ⟨packetGap, receiverDepth, chartFat, arrayGap, enlargement, clear, slack, collarReserve, landingDepth,
    margin, minimumLead, h1, h2, h3, h4, h5, hFat, h7, h8, h9, h10, h11, h12, hExtra, h13, h14, h15, h16,
    h17, hWin, h19, hGuardClear, h20, h21, h22, h23, hMargin, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ :=
    exists_scheduledOrdinaryEvent_lateScales_withExtraMesh M period scale fineT reserve nodeAperture collarMargin nativeFat qFat qClear
      receiverClear (max K KH) regularFat regularClear nativeGap nativeDepth arrayBound actualArrayGap stationaryMinimum
      stationaryGuard guard periodicFat need extra hEnlarge
  have hOrd := Nat.mul_le_mul_left (((32 * 32) ^ 3 + 54 : ℕ))
    (projectedOutletWindowWidth_mono_count M scale packetGap (le_max_left K KH))
  have hNative := projectedOutletWindowWidth_mono_count period scale nativeGap (le_max_right K KH)
  have hNatCast := Int.ofNat_le.mpr hNative
  have hClip : (projectedOutletWindowWidth period scale KH nativeGap : ℤ) + 2 * (reserve : ℤ) ≤
      wideNativeGridScale fineT enlargement := (add_le_add hNatCast le_rfl).trans hWin
  exact ⟨packetGap, receiverDepth, chartFat, arrayGap, enlargement, clear, slack, collarReserve, landingDepth,
    margin, minimumLead, h1, h2, h3, h4, h5, hOrd.trans_lt hFat, h7, h8, h9, h10, h11, h12, hExtra, h13, h14, h15, h16,
    h17, hClip, h19, hGuardClear, h20, h21, h22, h23, hOrd.trans_lt hMargin, h25, h26, h27, h28, h29, h30,
    h31, h32, h33⟩

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! The early source choices and the late geometric budget for ordinary events. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton





namespace OrdinaryLateScalars

variable {M : ℕ+} {E : OrdinaryScalarInputs M} {qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ}





theorem choose (E : OrdinaryScalarInputs M) (qFat qClear requestedArrayGap stationaryMinimum stationaryGuard : ℕ) :
    Nonempty (OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard) := by
  let extra (gap : ℕ) := max E.minimum (max stationaryGuard
    (ordinaryCohortShoulderMesh M E.period E.sourceRadius E.collarCutoff stationaryGuard E.maxPorts E.arrayBound
      E.reserve E.scale E.nativeK E.nativeFat E.regularFat E.regularClear E.nativeGap E.nativeDepth gap))
  obtain ⟨packetGap, receiverDepth, chartFat, arrayGap, enlargement, clear, slack, collarReserve, landingDepth,
    margin, minimumLead, h1, h2, h3, h4, h5, hFat, h7, h8, h9, h10, h11, h12, h13, h14, hExtra, h15,
    h16, h17, hWin, h19, hGuardClear, h20, h21, h22, h23, hMargin, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ :=
    exists_scheduledOrdinaryEvent_distinctOutletLateScales_withExtraMesh M E.period E.scale E.fineT E.reserve
      E.nodeAperture E.collarMargin E.nativeFat qFat qClear E.receiverClear E.receiverK E.nativeK
      E.regularFat E.regularClear E.nativeGap E.nativeDepth E.arrayBound requestedArrayGap
      stationaryMinimum stationaryGuard E.guard E.periodicFat E.need extra E.enlarge
  have hNode : endpointAvoidanceWidth 24 M E.receiverAperture ≤ endpointAvoidanceWidth 24 M E.nodeAperture := by
    unfold endpointAvoidanceWidth
    gcongr
    exact E.hNodeReceiver
  exact ⟨⟨packetGap, receiverDepth, chartFat, arrayGap, enlargement, clear, slack, collarReserve, landingDepth,
    margin, minimumLead, h1, h2, h3, h4, h5, hFat, h7, h8, h9, h10, h12, h11, h13, h14,
    (le_max_left _ _).trans ((le_max_right _ _).trans hExtra),
    (le_max_right _ _).trans ((le_max_right _ _).trans hExtra), h15, (le_max_left _ _).trans hExtra,
    h16, h17, hWin, h19, hGuardClear, h20, h21, h22,
    (fun j => ((Nat.add_le_add_right (Nat.add_le_add_left hNode _) _)).trans (h23 j)),
    hMargin, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩⟩

variable (L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard)



























end OrdinaryLateScalars

end ContinuousRectangleTilings.LiteralCohortTags

end

/-! Choose the actual source budget before stationary or parking geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 18500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray RectilinearNetworkSkeleton



/-- Clock and phase choices are available before array and source counts.
The late callback accepts the stationary count and clearances independently. -/
theorem exists_ordinarySourcePlanner_preselectedMinimum_four_p2mProof_0aff4d3ae78b {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ Dq : ℕ, 0 < Dq ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    Dq ≤ (M : ℕ) → ∀ floor : ℕ, ∃ width : ℕ, 0 < width ∧ floor ≤ width ∧
    ∀ guard : ℤ, 0 ≤ guard → ∃ phase : OrdinarySourcePhase M,
    ∀ reserve : ℕ, (phase.period : ℤ) ∣ (reserve : ℤ) → 0 < reserve →
    ∀ scaleFloor : ℕ, ∃ scale : ℕ,
      0 < scale ∧ scaleFloor ≤ scale ∧ Nat.ModEq (phase.period : ℕ) scale 1 ∧ Nat.ModEq (M : ℕ) scale 1 ∧
    ∀ collarFloor fatFloor padFloor openingFloor physicalFloor : ℕ,
    ∃ physicalMinimum nodeAperture fineT pad opening : ℕ, physicalFloor ≤ physicalMinimum ∧
      ∀ maxPorts : ℕ,
    ∃ (E : OrdinaryScalarInputs M) (bound : ℕ),
      E.physicalMinimum = physicalMinimum ∧ E.nodeAperture = nodeAperture ∧ E.fineT = fineT ∧
      E.pad = pad ∧ E.opening = opening ∧ E.period = phase.period ∧ E.scale = scale ∧ E.reserve = reserve ∧ E.maxPorts = maxPorts ∧
      E.minimum = phase.minimum ∧ E.aperture = phase.aperture ∧ E.sourceRadius = phase.sourceRadius ∧
      E.collarCutoff = phase.collarCutoff ∧ E.need = phase.need ∧ E.guard = guard ∧
      collarFloor ≤ E.collarMargin ∧ fatFloor ≤ E.nodeAperture ∧ padFloor ≤ E.pad ∧
      openingFloor ≤ E.opening ∧ physicalFloor ≤ E.physicalMinimum ∧
      (phase.period : ℕ) ∣ E.fineT ∧ (M : ℕ) ∣ E.fineT ∧
      ∀ stationaryBound : ℕ, ∃ qFat qClear : ℕ, 0 < qFat ∧ 0 < qClear ∧
      ∀ (requestedArrayGap stationaryMinimum stationaryGuard : ℕ),
      ∃ L : OrdinaryLateScalars E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard,
        ShoulderedScheduledEventAtScalars P movie M width E.minimum phase.lower phase.upper E.aperture E.guard
          E.sourceRadius E.collarCutoff E.need E.period E.reserve E.scale E.nativeK E.nativeFat
          E.periodicFat E.receiverK E.receiverAperture E.pad E.fineT E.maxPorts stationaryBound E.arrayBound
          E.regularFat E.regularClear L.packetGap L.receiverDepth L.chartFat E.nativeGap E.nativeDepth bound := by
  classical
  obtain ⟨Dq, hDq, solve⟩ := exists_uniformShoulderedScheduledOrdinaryWallEvent_sourceCountsFirst_four hP movie
  refine ⟨Dq, hDq, fun M hM hDM floor => ?_⟩
  obtain ⟨width, hWide, hFloor, solve⟩ := solve M hM hDM floor
  refine ⟨width, hWide, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨qMinimum, hQM, minimum, lower, upper, ordinaryTime, ordinaryTransverse, aperture, sourceRadius, collarCutoff, need,
    hMin, hLo, hUp, hOrd, hTransverse, hAperture, hRadius, hTransWidth, hNeed, hNeedEq,
    c, d, period, hCD, hc, hd, hMP, hPeriod, solve⟩ := solve guard hGuard
  let phase : OrdinarySourcePhase M :=
    ⟨period, minimum, lower, upper, ordinaryTime, aperture, sourceRadius, collarCutoff, need,
      hMP, hMin, hLo, hUp, hOrd, hAperture, hRadius⟩
  refine ⟨phase, fun reserve hReserve hReservePos scaleFloor => ?_⟩
  obtain ⟨scale, hScale, hScaleFloor, hQScale, hPhase, hMPhase, KH, nativeFat, nativeClear, hNativeFat, hNativeClear,
    periodicFat, K, receiverAperture, receiverClear, hRecAp, hRecClear, solve⟩ := solve reserve hReserve hReservePos scaleFloor
  refine ⟨scale, hScale, hScaleFloor, hPhase, hMPhase, ?_⟩
  intro collarFloor fatFloor padFloor openingFloor physicalFloor
  let collarMargin := max reserve collarFloor
  let node := receiverAperture + reserve + (nativeFat + 2 * reserve) + minimum + guard.toNat + fatFloor + 1
  let baseFat := max minimum fatFloor
  let basePad := max node padFloor
  obtain ⟨nativeAperture, pad, fineT, opening, hAp2, hFat, hPad, hApPad, hPadT, hPT, hMT, hOpening, hOpenFit,
    enlarge, solve⟩ := solve baseFat basePad openingFloor
  let physical := max physicalFloor (max opening (max (max aperture collarMargin) periodicFat))
  refine ⟨physical, node, fineT, pad, opening, le_max_left _ _, fun maxPorts => ?_⟩
  obtain ⟨arrayBound, regularFat, regularClear, hRFat, hRClear, sourceBound, solve⟩ := solve maxPorts
  let nativeGap := max nativeClear regularClear
  let nativeDepth := scale * (period : ℕ) + nativeGap
  have hNode (x : ℕ) (h : x ≤ receiverAperture + reserve + (nativeFat + 2 * reserve) + minimum + fatFloor) :
      x < node := by dsimp only [node]; omega
  have hNodeGuard : guard ≤ (node : ℤ) := by
    dsimp only [node]
    push_cast
    rw [Int.toNat_of_nonneg hGuard]
    omega
  have hPhysicalWidth : max (max aperture collarMargin) periodicFat ≤ physical :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hPhysicalOpen : 14 * fineT + 3 * pad ≤ physical :=
    hOpenFit.trans ((le_max_left _ _).trans (le_max_right _ _))
  let E : OrdinaryScalarInputs M := {
    period := period
    scale := scale
    minimum := minimum
    aperture := aperture
    sourceRadius := sourceRadius
    collarCutoff := collarCutoff
    guard := guard
    need := need
    reserve := reserve
    collarMargin := collarMargin
    nativeFat := nativeFat
    nativeClear := nativeClear
    periodicFat := periodicFat
    receiverK := K
    nativeK := KH
    receiverAperture := receiverAperture
    receiverClear := receiverClear
    nodeAperture := node
    fineT := fineT
    pad := pad
    opening := opening
    physicalMinimum := physical
    maxPorts := maxPorts
    arrayBound := arrayBound
    regularFat := regularFat
    regularClear := regularClear
    nativeGap := nativeGap
    nativeDepth := nativeDepth
    hNodeReceiver := (hNode _ (by omega)).le
    hNodePad := (le_max_left _ _).trans hPad
    hNodeReserve := hNode _ (by omega)
    hNodeFat := max_le (hNode _ (by omega)).le (hNode _ (by omega)).le
    hNodeGuard := hNodeGuard
    hPhysicalWidth := hPhysicalWidth
    hPhysicalOpening := hPhysicalOpen
    hCollar := le_max_left _ _
    hNativeGap := le_max_left _ _
    hRegularGap := le_max_right _ _
    hNativeDepth := le_rfl
    enlarge := fun requested => by
      obtain ⟨e, hMesh, _, hPeriod, _, hDiv, _⟩ := enlarge requested
      exact ⟨e, hMesh, hPeriod, hDiv⟩ }
  refine ⟨E, sourceBound nativeGap nativeDepth, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    le_max_right _ _, (hNode _ (by omega)).le, (le_max_right _ _).trans hPad, hOpening, le_max_left _ _, hPT, hMT, ?_⟩
  intro stationaryBound
  obtain ⟨qFat, qClear, hQF, hQC, solve⟩ := solve stationaryBound
  refine ⟨qFat, qClear, hQF, hQC, fun requestedArrayGap stationaryMinimum stationaryGuard => ?_⟩
  obtain ⟨L⟩ := OrdinaryLateScalars.choose E qFat qClear requestedArrayGap stationaryMinimum stationaryGuard
  exact ⟨L, solve L.packetGap L.receiverDepth L.chartFat nativeGap nativeDepth L.hPacket L.hChart
    L.hReceiverGap L.hReceiverDepth E.hNativeGap E.hRegularGap E.hNativeDepth⟩



end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.exists_ordinarySourcePlanner_preselectedMinimum_four_p2mProof_0aff4d3ae78b := @ContinuousRectangleTilings.LiteralCohortTags.exists_ordinarySourcePlanner_preselectedMinimum_four_p2mProof_0aff4d3ae78b
