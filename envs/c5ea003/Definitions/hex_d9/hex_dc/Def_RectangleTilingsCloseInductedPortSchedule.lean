-- Prove2me | Definitions.hex_d9.hex_dc.Def_RectangleTilingsCloseInductedPortSchedule
-- name    : RectangleTilingsCloseInductedPortSchedule
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:47:16.567577+00:00
-- url     : https://prove2.me/theorems/d9dcb6f4-9086-5d49-a230-84d282864a57
-- title:
--   RectangleTilingsCloseInductedPortSchedule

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_aa.hex_6b.Def_RectangleTilingsSparseParkedBoundaries
import Definitions.hex_4f.hex_66.Def_RectangleTilingsGatheredPortClosure
import Definitions.hex_dc.hex_83.Def_RectangleTilingsScheduledPortInduction
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_51.hex_0f.Def_RectangleTilingsSparseInventoryTraces
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
import Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
import Definitions.hex_5f.hex_b5.Def_RectangleTilingsPrescribedSparseChargeBridge
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_dd.hex_6c.Def_RectangleTilingsParticleRestGaps
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Close the chronological physical schedule through its terminal gather. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.SparseRelationRealization

open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseContextTransport

def bridgeHeightBudget (M L Q : ℕ) : ℕ :=
  4 * M + L * (88 * M ^ 3 + 4 * M) + 40 * Q * M

/-- Close a schedule specified by its actual one-cluster transition.
The recorded work envelopes leave room for the literal final bridge. -/
theorem exists_fill_of_inductedPortSchedule_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ C : ℕ, 0 < C ∧ D ≤ C ∧ ∀ N : ℕ, ∃ L Q : ℕ,
        ∀ {ι : Type} [DecidableEq ι] (a g S : ℕ) (_ha : 0 < a) (base : HalfOpenLatticeBox 2)
        (bottom : ProtectedPortBlock P M base a) (events : Finset ι) (clusters : Finset (Finset ι))
        (ordered : List (Finset ι)) (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ)
        (depth : ι → ℕ) (padding : ℕ) (work : ℕ → ℕ) (ready : ℕ → Boundary a → Prop)
        (before gatherHeight capHeight : ℕ) (target gatherIn mid capIn : Boundary a) (topHoles : Finset (Site 3)),
      let bh := bridgeHeightBudget M L Q
      let hull := fun T => eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) T
      let band := fun T => sidePortWorkInterval M padding work (hull T)
      let absorption := fun T => sidePortAbsorptionInterval M padding (hull T)
      let atStep := fun j => ordered.getD j ∅
      let lowerHoles := bottom.holes ∪ absoluteSidePortHoles events F level depth
      let start := bottom.start
      D ≤ (M : ℕ) → C ≤ a → Nat.ModEq (M : ℕ) a 1 → 6 * C ≤ g → relationGap Q a (M : ℕ) g ≤ S →
      (∀ j, (chargeBridgeWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j) →
      bottom.input = Boundary.empty a →
      IsEventPartition events clusters → ordered.toFinset = clusters →
      ordered.Pairwise (fun A B => (band A).upper < (band B).lower) →
      (∀ T ∈ clusters, bottom.finish ≤ (band T).lower) →
      bottom.finish + (bh : ℤ) ≤ start + (before : ℤ) →
      (∀ T ∈ clusters, (band T).upper + (bh : ℤ) ≤ start + (before : ℤ)) →
      ready 0 bottom.parked →
      (∀ j B, ready j B → IsSparse M base S g (B.normalizeHeights M) ∧ B.anchors.card ≤ N) →
      (∀ j < ordered.length, ∀ old : Boundary a, ready j old →
        ∃ block : ProtectedPortBlock P M base a,
          block.start = (absorption (atStep j)).lower ∧
          block.absorptionHeight = (absorption (atStep j)).width ∧
          block.dispersalHeight ≤ work (hull (atStep j)).width ∧
          block.holes = absoluteSidePortHoles (atStep j) F level depth ∧
          PhaseMatched (M : ℕ) old block.input ∧ ready (j + 1) block.parked) →
      (M : ℕ) ∣ before → (M : ℕ) ∣ gatherHeight →
      target.anchors.card ≤ N → IsSparse M base S g target →
      PhaseMatched (M : ℕ) target gatherIn →
      PositiveBoundaryStage P base.finsetCells gatherIn mid ∅ (start + (before : ℤ)) gatherHeight →
      PhaseMatched (M : ℕ) mid capIn →
      PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
        (start + ((before + gatherHeight : ℕ) : ℤ)) capHeight →
      finiteRegionCharge P (tailPrismCells start (before + gatherHeight + capHeight) base.finsetCells \
        (lowerHoles ∪ topHoles)) = 0 →
      FiniteRegionTiling P (tailPrismCells start (before + gatherHeight + capHeight) base.finsetCells \
        (lowerHoles ∪ topHoles)) := by
  obtain ⟨D, hD, hClosure⟩ := exists_fill_of_phaseMatched_lower_and_gathered_cap hP
  obtain ⟨Ci, _, hInduct⟩ := exists_inductedProtectedPortMovie_uniform_threshold hP
  refine ⟨D, hD, fun M hM => ?_⟩
  obtain ⟨Cb, hCb, hDB, hFill⟩ := hClosure M hM
  let C := max Ci Cb
  have hi : Ci ≤ C := le_max_left _ _
  have hb : Cb ≤ C := le_max_right _ _
  refine ⟨C, hCb.trans_le hb, hDB.trans hb, fun N => ?_⟩
  obtain ⟨L, Q, hFill⟩ := hFill N
  refine ⟨L, Q, ?_⟩
  intro ι inst a g S ha base bottom events clusters ordered F level depth padding work ready before
    gatherHeight capHeight target gatherIn mid capIn topHoles
  dsimp only
  intro hDM hCa hPhase hg hSG hWide hInput hPart hOrder hDis hEarliest hAfterBottom hAfter
    hReady hState hAdvance hBefore hG hTarget hSparseTarget hGatherIn hGather hm hTop hZero
  let G := relationGap Q a (M : ℕ) g
  let bh := bridgeHeightBudget M L Q
  have hGg : g ≤ G := (relationGap_spec Q a (M : ℕ) g).1
  have hWide' (j : Fin 2) : (relationWidth Q a (M : ℕ) g : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hWide j)
  have hBase := relationWidth_baseThick M Q a g Ci (hi.trans hCa) base hWide'
  have hRest (j : ℕ) (B : Boundary a) (hB : ready j B) : RestLayout Ci base B := by
    have hp := (hState j B hB).1.bottomPortClearance (hi.trans hCa)
      ((Nat.mul_le_mul_left _ hi).trans hg) (hGg.trans hSG) hBase
    exact ⟨hp.baseThick, hp.nested, hp.lowerGap, hp.upperGap, hp.separated⟩
  obtain ⟨physical, H, offset, hValid, hH, hOffset, hLast, hNone, hLower, _⟩ :=
    hInduct M hM base a bottom events clusters ordered F level depth padding work ready
      (hi.trans hCa) hPhase hInput hPart hOrder hDis hEarliest hReady hRest hAdvance
  have hTime : H + bh ≤ before := by
    have ht : bottom.start + (H : ℤ) + (bh : ℤ) ≤ bottom.start + (before : ℤ) := by
      by_cases he : ordered = []
      · rwa [hNone he]
      · have hp : 0 < ordered.length := List.length_pos_iff.mpr he
        let j := ordered.length - 1
        have hj : j + 1 = ordered.length := by dsimp [j]; omega
        have hj' : j < ordered.length := by omega
        have hc : ordered.getD j ∅ ∈ clusters := by
          rw [← hOrder, List.getD_eq_getElem _ _ hj']
          exact List.mem_toFinset.mpr (List.getElem_mem hj')
        have hZ := hAfter (ordered.getD j ∅) hc
        have hL := hLast j hj
        change _ ≤ (sidePortWorkInterval M padding work
          (eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) (ordered.getD j ∅))).upper at hL
        exact (add_le_add_left hL (bh : ℤ)).trans hZ
    omega
  let parked := physical.normalizeHeights M
  have hSource : IsSparse M base G g parked := by
    have h := (hState ordered.length physical hValid).1
    exact ⟨h.height, h.margin, fun u hu v hv hne => (h.separated u hu v hv hne).lower_gap
      (Int.ofNat_le.mpr hSG)⟩
  have hDest : IsSparse M base G g target :=
    ⟨hSparseTarget.height, hSparseTarget.margin, fun u hu v hv hne =>
      (hSparseTarget.separated u hu v hv hne).lower_gap (Int.ofNat_le.mpr hSG)⟩
  exact hFill a g ha base physical parked target gatherIn mid capIn bottom.start H offset before gatherHeight capHeight
    (bottom.holes ∪ absoluteSidePortHoles events F level depth) topHoles hDM (hb.trans hCa) hPhase
    ((Nat.mul_le_mul_left _ hb).trans hg) (hState ordered.length physical hValid).2 hTarget hSource hDest hWide
    bottom.startPhase hH hOffset hBefore hG hTime (physical.phaseMatched_normalizeHeights M)
    hLower hGatherIn hGather hm hTop hZero

end ContinuousRectangleTilings.SparseRelationRealization


