-- Prove2me | Definitions.hex_43.hex_a3.Def_RectangleTilingsUpperCapRecodingInventory
-- name    : RectangleTilingsUpperCapRecodingInventory
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:56:08.531572+00:00
-- url     : https://prove2.me/theorems/43a38429-d575-56e5-9ae7-83d9b2fc86ab
-- title:
--   RectangleTilingsUpperCapRecodingInventory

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
import Definitions.hex_0d.hex_dc.Def_RectangleTilingsRecodingSourceClearance
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_ed.hex_bd.Def_RectangleTilingsEventRecodingWindows
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_c5.hex_a5.Def_RectangleTilingsScheduledWaitingInventory
import Definitions.hex_e7.hex_3e.Def_RectangleTilingsScheduledRecodingIntervals
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual upper-cap recoding window has a stationary raw inventory.
Each such owner is already active at the cap or is one of the protected
owners encountered by the literal crossing of the last event. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.UpperCapRecodingWindow

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem window_clear (R : UpperCapRecodingWindow S) :
    ∀ D ∈ S.clusters, (S.band D).upper ≤ R.window.lower ∨ R.window.upper ≤ (S.band D).lower := by
  rcases R.location with ⟨_, hClear⟩ | ⟨C, hC, _, _, hWindow, _⟩
  · exact fun D hD => Or.inl (hClear D hD)
  · rw [hWindow]
    exact S.recodingInterval_clear C hC



theorem stationary_owner_cap_or_crossing (R : UpperCapRecodingWindow S)
    (hHeight : 0 < S.recodingHeight) {minimum bound clearance : ℕ}
    (hCap : top + 1 < minimum)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (V : ScheduledWaitingInventory P A I B movie minimum bound clearance kind R.window.lower S.recodingHeight)
    (q : ι) (hq : q ∈ V.active) :
    q ∈ physicalCapInventory I A B movie true ∨ q ∈ physicalMovieBandInventory I B movie R.crossing := by
  have hqI := V.subset hq
  have hW := R.window.width_cast
  rw [R.width] at hW
  have hH : (0 : ℤ) < S.recodingHeight := Int.natCast_pos.mpr hHeight
  have hAt := (V.active_iff q hqI (R.window.upper - 1) (by omega) (by omega)).mpr hq
  rcases R.location with ⟨hFinish, _⟩ | ⟨C, hC, _, hDir, hWindow, _⟩
  · have hCapTime : A.upper movie - ((top + 1 : ℕ) : ℤ) ≤ R.window.upper - 1 ∧
        R.window.upper - 1 < A.upper movie := by rw [hFinish]; push_cast; omega
    have hTouch := ((hGeom q hqI).cap_active_iff true (top + 1) hCap (R.window.upper - 1) hCapTime).mp hAt
    exact Or.inl ((mem_physicalCapInventory I A B movie true q).mpr ⟨hqI, hTouch⟩)
  · have hUpper : R.window.upper = (S.band C).lower := by
      rw [hWindow]
      simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
        Bool.false_eq_true, if_false]
    have hFace : S.recodingEmitFace C = R.window.upper := by
      rw [hUpper]
      simp only [ScheduledDirectionalMovie.recodingEmitFace, hDir, Bool.false_eq_true, if_false]
    have hNe := S.regular_endpoint_ne_recodingEmitFace C hC hHeight q hqI (V.nonrun q hq) true
    change (B q).upper movie ≠ S.recodingEmitFace C at hNe
    rw [hFace] at hNe
    have hPhysical : (B q).lower movie ≤ R.window.upper ∧ R.window.upper < (B q).upper movie := by omega
    have hBand := S.band_bounds C hC
    refine Or.inr ((mem_physicalMovieBandInventory I B movie R.crossing q).mpr
      ⟨hqI, R.window.upper, ?_, hPhysical⟩)
    change R.window.upper ≤ R.window.upper ∧ R.window.upper < A.upper movie - (top : ℤ)
    rw [hUpper]
    exact ⟨le_rfl, hBand.2.1.trans_le hBand.2.2.1⟩



end ContinuousRectangleTilings.UpperCapRecodingWindow


