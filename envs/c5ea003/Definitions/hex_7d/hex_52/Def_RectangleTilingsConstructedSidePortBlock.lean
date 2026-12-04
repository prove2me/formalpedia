-- Prove2me | Definitions.hex_7d.hex_52.Def_RectangleTilingsConstructedSidePortBlock
-- name    : RectangleTilingsConstructedSidePortBlock
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:47:37.595726+00:00
-- url     : https://prove2.me/theorems/7d527ac9-0c91-5927-be44-91080456c727
-- title:
--   RectangleTilingsConstructedSidePortBlock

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
import Mathlib.Data.List.GetD
import Definitions.hex_87.hex_ca.Def_RectangleTilingsPhysicalPortStorage
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_aa.hex_6b.Def_RectangleTilingsSparseParkedBoundaries
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
import Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
import Definitions.hex_eb.hex_01.Def_RectangleTilingsSidePortEmission
import Definitions.hex_e5.hex_28.Def_RectangleTilingsSideContactStage
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
import Definitions.hex_ba.hex_b8.Def_RectangleTilingsPhysicalPortPackets
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_b1.hex_b4.Def_RectangleTilingsOrientedCarrierTransfer
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
import Definitions.hex_9c.hex_93.Def_RectangleTilingsContactFamilyMovies
import Definitions.hex_eb.hex_73.Def_RectangleTilingsConstructedContactFamily
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The complete physical side block at its scheduled height. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours SparseContextTransport ParticleParking
open SparseRelationRealization MultiDenseTransferChain ConstructedContactFamily DenseDispersalStages

/-- Absorb the original event boxes, allocate their local work, and
store their particles while the old parked particles keep their sites. -/
theorem exists_constructedSidePortBlock_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ Cabs : ℕ, 0 < Cabs ∧ ∀ {ι κ : Type} (T : Finset ι) (base : HalfOpenLatticeBox 2)
      (F : ι → HalfOpenLatticeBox 2) (level : ι → ℤ) (depth : ι → ℕ)
      (a C K padding S B B₀ g Q N J W farGap : ℕ) (ha : 0 < a) (hK : 0 < K)
      (previous : Boundary a) (forbidden : Finset κ) (O : κ → HalfOpenLatticeBox 2) (G : ℤ),
      let buffer := max C Cabs
      let extent := workBudget B a (M : ℕ) g S B₀
      let hull := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) T
      let abs := sidePortAbsorptionInterval M padding hull
      C₀ ≤ C → C ≤ (M : ℕ) → buffer ≤ a → Cabs ≤ padding → 2 * (M : ℕ) ≤ padding →
      Nat.ModEq (M : ℕ) a 1 → (M : ℕ) ∣ K → K * K ≤ B → a * K ≤ B₀ →
      6 * buffer ≤ g → g ≤ S → S ≤ farGap → a ≤ W →
      isolation (Q + N) (M : ℕ) a a g ≤ (S : ℤ) → isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) →
      T.Nonempty → T.card * B ≤ N → previous.anchors.card ≤ Q →
      (∀ j, ((2 * extent : ℕ) : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (buffer : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, 2 * ((a * K : ℕ) : ℤ) + 2 * (buffer : ℤ) ≤ base.upper j - base.lower j) →
      (∀ p ∈ T, (F p).IsNestedIn base) →
      (∀ p ∈ T, ∀ j, ∃ n : ℕ, n ≤ K ∧ (F p).upper j - (F p).lower j = ((a * n : ℕ) : ℤ)) →
      (∀ p ∈ T, ∀ j, (F p).lower j = base.lower j ∨ (buffer : ℤ) ≤ (F p).lower j - base.lower j) →
      (∀ p ∈ T, ∀ j, (F p).upper j = base.upper j ∨ (buffer : ℤ) ≤ base.upper j - (F p).upper j) →
      (hull.width : ℤ) < G →
      ((S + 2 * (extent + C) + 2 * (a * K) : ℕ) : ℤ) ≤ G →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
        sourceWindowsClear G (tailPrismBox (level p) (depth p) (F p)) (tailPrismBox (level q) (depth q) (F q))) →
      (∀ p ∈ T, ∀ u ∈ previous.anchors, (F p).SeparatedBy (square a u) ((S + extent + C + a * K : ℕ) : ℤ)) →
      IsSparse M base S g (previous.normalizeHeights M) →
      forbidden.card ≤ J → (∀ t ∈ forbidden, ∀ j, (O t).upper j - (O t).lower j ≤ (W : ℤ)) →
      (∀ u ∈ previous.anchors, ∀ t ∈ forbidden, (square a u).SeparatedBy (O t) (farGap : ℤ)) →
      (∀ j, (ParticleParking.threshold (J + Q) N W (M : ℕ) farGap : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (transportWidth Q N a (M : ℕ) S g : ℤ) ≤ base.upper j - base.lower j) →
      ∃ block : ProtectedPortBlock P M base a,
        block.start = abs.lower ∧ block.absorptionHeight = abs.width ∧
        block.holes = absoluteSidePortHoles T F level depth ∧
        block.dispersalHeight ≤ (T.card + Q) * (B * (28 * (M : ℕ))) + 40 * N * (M : ℕ) ∧
        PhaseMatched (M : ℕ) previous block.input ∧
        IsSparse M base S g (block.parked.normalizeHeights M) ∧
        block.parked.anchors.card ≤ previous.anchors.card + N ∧
        (∀ u ∈ block.parked.anchors, ∀ t ∈ forbidden, (square a u).SeparatedBy (O t) (farGap : ℤ)) := by
  classical
  obtain ⟨C₀, hC₀, hStorage⟩ := exists_storeConstructedPhysicalPortBlock_uniform_threshold hP
  refine ⟨C₀, hC₀, fun M hM => ?_⟩
  obtain ⟨Cabs, hCabs, hEmit⟩ := hP.exists_sideContactStage_three M hM
  refine ⟨Cabs, hCabs, ?_⟩
  intro ι κ T base F level depth a C K padding S B B₀ g Q N J W farGap ha hK previous forbidden O G
  dsimp only
  intro hC hCM hBa hPad hPadM hPhase hKd hB hB₀ hg hgS hSfar hAW hIso hIsoLocal
    hT hN hQ hWidth hBase hBaseF hNest hCount hLo hHi hRange hGap hSep hOldClear
    hOld hJ hO hOldAway hRoom hTransport
  let buffer := max C Cabs
  have hCB : C ≤ buffer := le_max_left _ _
  have hAbsB : Cabs ≤ buffer := le_max_right _ _
  have hCa : C ≤ a := hCB.trans hBa
  have hCg : 6 * C ≤ g := (Nat.mul_le_mul_left _ hCB).trans hg
  have hBcoord (j : Fin 2) : (C : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr hCB).trans (hBase j)
  let old := previous.normalizeHeights M
  let extent := workBudget B a (M : ℕ) g S B₀
  let hull := eventPhysicalHull (fun p => sidePortEvent (level p) (depth p)) T
  let abs := sidePortAbsorptionInterval M padding hull
  have hOldHeight (u : Site 2) (hu : u ∈ old.anchors) : old.height u ≤ padding :=
    (hOld.height u hu).2.le.trans hPadM
  have hG' : 6 * (buffer : ℤ) + 2 * ((a * K : ℕ) : ℤ) ≤ G := by
    push_cast at hGap
    omega
  have hOldClear' (p : ι) (hp : p ∈ T) (u : Site 2) (hu : u ∈ old.anchors) :
      (F p).SeparatedBy (square a u) (6 * (buffer : ℤ) + ((a * K : ℕ) : ℤ)) := by
    apply (hOldClear p hp u hu).lower_gap
    push_cast
    omega
  obtain ⟨origin, front, active, hCross, hClear, hReach, hStart, hH, _, hAnchors, hTypes, hStage, _⟩ :=
    hEmit base T F level depth a K padding buffer ha hK old G hKd hAbsB hBa hPad hT hPhase
      (hOld.bottomPortClearance hBa hg hgS hBase) hOldHeight hBaseF hNest hCount hLo hHi hG' hSep hOldClear' hRange
  let sizes : ↥T → Box 2 := fun _ _ => ⟨K, hK⟩
  let packet (p : ↥T) := fullPhysicalPortPacket (origin p.val) a (sizes p)
    (fun u => if (square a u).finsetCells ⊆ (F p.val).finsetCells then front p.val + depth p.val else front p.val)
  let carrier (p : ι) := macroGridBox (origin p) a (fun _ => (⟨K, hK⟩ : ℕ+))
  let physical (p : ι) := sidePortCarrierBoundary (origin p) a ha (fun _ => ⟨K, hK⟩)
    (F p).finsetCells (front p) (depth p)
  have hFamily : IsFamilyBoundary Finset.univ (fun p => (packet p).boundary a ha) active := by
    have hf : IsFamilyBoundary (Finset.univ : Finset ↥T) (fun p => physical p.val) active :=
      (isFamilyBoundary_attach_iff T physical active).mpr ⟨hAnchors, hTypes⟩
    apply hf.congr_packets
    intro p _
    exact agrees_symm (fullPhysicalPortPacket_agrees_side _ _ _ _ _ _ _)
  have hContact (p : ↥T) : AmbientContact C base ((packet p).carrier a) := by
    have hp : Sum.inl p.val ∈ T.disjSum old.anchors := Finset.inl_mem_disjSum.mpr p.property
    have hc := hClear.mono hCB
    exact ⟨hc.nested (.inl p.val) hp, hc.lowerGap (.inl p.val) hp, hc.upperGap (.inl p.val) hp⟩
  have hReach' (p : ↥T) (j : Fin 2) : (F p.val).lower j - (carrier p.val).lower j ≤ ((a * K : ℕ) : ℤ) ∧
      (carrier p.val).upper j - (F p.val).upper j ≤ ((a * K : ℕ) : ℤ) := hReach p.val p.property j
  have hGap' (p q : ↥T) (hne : p ≠ q) :
      ((packet p).carrier a).SeparatedBy ((packet q).carrier a) ((S + 2 * (extent + C) : ℕ) : ℤ) := by
    have hne' : p.val ≠ q.val := fun h => hne (Subtype.ext h)
    have hs : (F p.val).SeparatedBy (F q.val) G :=
      sidePort_horizontalClear_of_cluster T F level depth p.property q.property G hRange
        (hSep p.val p.property q.val q.property hne')
    obtain ⟨j, hh | hh⟩ := hs
    all_goals
      have hp := hReach' p j
      have hq := hReach' q j
      refine ⟨j, ?_⟩
      change (carrier p.val).upper j + _ ≤ (carrier q.val).lower j ∨
        (carrier q.val).upper j + _ ≤ (carrier p.val).lower j
      push_cast at hGap ⊢
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hOldGap (p : ↥T) (u : Site 2) (hu : u ∈ old.anchors) :
      ((packet p).carrier a).SeparatedBy (square a u) ((S + extent + C : ℕ) : ℤ) := by
    obtain ⟨j, hh | hh⟩ := hOldClear p.val p.property u hu
    all_goals
      have hp := hReach' p j
      refine ⟨j, ?_⟩
      change (carrier p.val).upper j + _ ≤ (square a u).lower j ∨
        (square a u).upper j + _ ≤ (carrier p.val).lower j
      push_cast at hh ⊢
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hCt (p : ↥T) : 0 < (packet p).occupied.card ∧ (packet p).occupied.card ≤ B := by
    change 0 < (Finset.univ : Finset (Offset (sizes p))).card ∧ (Finset.univ : Finset (Offset (sizes p))).card ≤ B
    have hPos : 0 < K * K := Nat.mul_pos hK hK
    simpa only [Finset.card_univ, Offset, Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two, sizes] using And.intro hPos hB
  letI : Nonempty ↥T := let ⟨p, hp⟩ := hT; ⟨⟨p, hp⟩⟩
  have haB₀ : a ≤ B₀ := (by simpa using Nat.mul_le_mul_left a hK : a ≤ a * K).trans hB₀
  obtain ⟨block, parked, hIn, hSt, hHt, hHoles, hBudget, hStored, hSparse, hCard, hAway⟩ :=
    hStorage M hM a C S B B₀ g Q N J W farGap ha base sizes packet old active hCross forbidden O
      abs.lower abs.width (absoluteSidePortHoles T F level depth)
      hC hCM hCa hCg hgS hSfar hAW haB₀ hIso hIsoLocal (by simpa using hN) hQ hWidth hBcoord hCt
      (fun _ _ => hB₀) hContact hGap' hOldGap hOld hJ hO hOldAway hRoom hTransport hFamily hStart hH hStage
  have hMatch : PhaseMatched (M : ℕ) previous block.input := by
    rw [hIn]
    exact previous.phaseMatched_normalizeHeights M
  refine ⟨block, hSt, hHt, hHoles, by simpa using hBudget, hMatch, ?_, ?_, ?_⟩
  · exact Boundary_normalized_isSparse block.parked
      (fun u hu => hSparse.margin u (hStored.1 ▸ hu))
      (fun u hu v hv hne => hSparse.separated u (hStored.1 ▸ hu) v (hStored.1 ▸ hv) hne)
  · simpa only [← hStored.1] using hCard
  · exact fun u hu t ht => hAway u (hStored.1 ▸ hu) t ht

end ContinuousRectangleTilings


