-- Prove2me | Definitions.hex_ae.hex_cd.Def_RectangleTilingsFixedRunParkingWaitingData
-- name    : RectangleTilingsFixedRunParkingWaitingData
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:55.037835+00:00
-- url     : https://prove2.me/theorems/aecd75e6-1228-597d-ae2c-2d196a5f07e0
-- title:
--   RectangleTilingsFixedRunParkingWaitingData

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
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_fb.hex_26.Def_RectangleTilingsWaitingLaneEnclosures
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ff.hex_ad.Def_RectangleTilingsWaitingChartOwnership
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Persistent global targets provide the literal lane hypotheses for
periodic waiting stages, including exact projected residual neutrality. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie ambient I source J obstacle gap margin)







theorem clears_nested_obstacle (need : ℕ) (hNeed : need ≤ gap)
    {τ : Type} (H : Finset τ) (native : τ → HalfOpenLatticeBox 3)
    (hCovered : ∀ q ∈ H, ∃ r ∈ J, (native q).IsNestedIn (obstacle r)) :
    ∀ p ∈ I, ∀ q ∈ H, (R.parked p).footprint.SeparatedBy (native q) (need : ℤ) := by
  intro p hp q hq
  obtain ⟨r, hr, hn⟩ := hCovered q hq
  obtain ⟨j, hj⟩ := (R.clears_obstacles p hp r hr).lower_gap (Int.ofNat_le.mpr hNeed)
  refine ⟨j, ?_⟩
  rcases hj with h | h
  · exact Or.inl (h.trans (hn j).1)
  · have hh := (hn j).2.2
    change (obstacle r).upper j + (need : ℤ) ≤ (R.parked p).footprint.lower j at h
    exact Or.inr (by omega)



end ContinuousRectangleTilings.FixedRunParking


