-- Prove2me | Definitions.hex_dc.hex_83.Def_RectangleTilingsScheduledPortInduction
-- name    : RectangleTilingsScheduledPortInduction
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:43:33.124511+00:00
-- url     : https://prove2.me/theorems/dc835d32-50d3-5d90-93f2-fa959563f682
-- title:
--   RectangleTilingsScheduledPortInduction

import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
import Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
import Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Build the chronological block family from the current parked state. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages ParticleRestGaps

/-- Run the finite block construction one cluster at a time. The
invariant may account for the cumulative number of parked particles. -/
theorem exists_inductedProtectedPortMovie_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
      (base : HalfOpenLatticeBox 2) (a : ℕ) (bottom : ProtectedPortBlock P M base a)
      {ι : Type} [DecidableEq ι] (events : Finset ι) (clusters : Finset (Finset ι))
      (ordered : List (Finset ι)) (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ)
      (depth : ι → ℕ) (padding : ℕ) (work : ℕ → ℕ) (ready : ℕ → Boundary a → Prop),
      let hull := fun D => eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) D
      let band := fun D => sidePortWorkInterval M padding work (hull D)
      let absorption := fun D => sidePortAbsorptionInterval M padding (hull D)
      let atStep := fun j => ordered.getD j ∅
      C ≤ a → Nat.ModEq (M : ℕ) a 1 → bottom.input = Boundary.empty a →
      IsEventPartition events clusters → ordered.toFinset = clusters →
      ordered.Pairwise (fun D E => (band D).upper < (band E).lower) →
      (∀ D ∈ clusters, bottom.finish ≤ (band D).lower) →
      ready 0 bottom.parked → (∀ j B, ready j B → RestLayout C base B) →
      (∀ j < ordered.length, ∀ old : Boundary a, ready j old →
        ∃ block : ProtectedPortBlock P M base a,
          block.start = (absorption (atStep j)).lower ∧
          block.absorptionHeight = (absorption (atStep j)).width ∧
          block.dispersalHeight ≤ work (hull (atStep j)).width ∧
          block.holes = absoluteSidePortHoles (atStep j) F level depth ∧
          PhaseMatched (M : ℕ) old block.input ∧ ready (j + 1) block.parked) →
      let holes := bottom.holes ∪ absoluteSidePortHoles events F level depth
      ∃ (parked : Boundary a) (H offset : ℕ),
        ready ordered.length parked ∧ (M : ℕ) ∣ H ∧ (M : ℕ) ∣ offset ∧
        (∀ j, j + 1 = ordered.length → bottom.start + (H : ℤ) ≤ (band (atStep j)).upper) ∧
        (ordered = [] → bottom.start + (H : ℤ) = bottom.finish) ∧
        PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (parked.shiftHeight offset)
          holes bottom.start H ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (parked.inventory M)) =
          finiteRegionCharge P holes := by
  classical
  obtain ⟨C, hC, hMovie⟩ := exists_scheduledProtectedPortMovie_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM base a bottom ι inst events clusters ordered F level depth padding work ready
  dsimp only
  intro ha hPhase hInput hPart hOrder hDis hBefore hFirst hRest hNext
  let hull (D : Finset ι) := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) D
  let band (D : Finset ι) := sidePortWorkInterval M padding work (hull D)
  let absorption (D : Finset ι) := sidePortAbsorptionInterval M padding (hull D)
  let atStep (j : ℕ) := ordered.getD j ∅
  let successor (j : ℕ) (previous : ProtectedPortBlock P M base a) : ProtectedPortBlock P M base a :=
    if h : j < ordered.length ∧ ready j previous.parked then (hNext j h.1 previous.parked h.2).choose else bottom
  let blocks : ℕ → ProtectedPortBlock P M base a := Nat.rec bottom successor
  have hB0 : blocks 0 = bottom := rfl
  have hBS (j : ℕ) (hj : j < ordered.length) (hr : ready j (blocks j).parked) :
      blocks (j + 1) = (hNext j hj (blocks j).parked hr).choose := by
    change successor j (blocks j) = _
    exact dif_pos ⟨hj, hr⟩
  have hInvar (j : ℕ) (hj : j ≤ ordered.length) : ready j (blocks j).parked := by
    induction j with
    | zero => exact hFirst
    | succ j ih =>
      have h := ih (by omega)
      have hj' : j < ordered.length := by omega
      rw [hBS j hj' h]
      exact (hNext j hj' (blocks j).parked h).choose_spec.2.2.2.2.2
  have hRecord (j : ℕ) (hj : j < ordered.length) :
      (blocks (j + 1)).start = (absorption (atStep j)).lower ∧
      (blocks (j + 1)).absorptionHeight = (absorption (atStep j)).width ∧
      (blocks (j + 1)).dispersalHeight ≤ work (hull (atStep j)).width ∧
      (blocks (j + 1)).holes = absoluteSidePortHoles (atStep j) F level depth ∧
      PhaseMatched (M : ℕ) (blocks j).parked (blocks (j + 1)).input := by
    have hr := hInvar j hj.le
    rw [hBS j hj hr]
    obtain ⟨hs, hh, hd, hholes, hm, _⟩ := (hNext j hj (blocks j).parked hr).choose_spec
    exact ⟨hs, hh, hd, hholes, hm⟩
  have hf := hMovie M hM base a blocks events clusters ordered F level depth padding work bottom.holes
    ha hPhase hInput rfl hPart hOrder hDis hBefore
    (fun j hj => let ⟨hs, hh, hd, he, _⟩ := hRecord j hj; ⟨hs, hh, hd, he⟩)
    (fun j hj => hRest j _ (hInvar j hj)) (fun j hj => (hRecord j hj).2.2.2.2)
  obtain ⟨H, offset, hFinish, _, _, hH, hOffset, hStage, hCharge⟩ := hf
  refine ⟨(blocks ordered.length).parked, H, offset, hInvar _ le_rfl, hH, hOffset, ?_, ?_, hStage, hCharge⟩
  · intro j hj
    have h := hRecord j (by omega)
    have hh := (blocks (j + 1)).finish_le_workInterval padding work (hull (atStep j)) h.1 h.2.1 h.2.2.1
    rw [hj] at hh
    exact hFinish.trans_le hh
  · intro he
    have hl : ordered.length = 0 := by simp [he]
    rw [hl, hB0] at hFinish
    exact hFinish

end ContinuousRectangleTilings


