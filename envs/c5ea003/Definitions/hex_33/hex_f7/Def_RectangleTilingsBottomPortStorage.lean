-- Prove2me | Definitions.hex_33.hex_f7.Def_RectangleTilingsBottomPortStorage
-- name    : RectangleTilingsBottomPortStorage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:48:04.889224+00:00
-- url     : https://prove2.me/theorems/33f70516-eb27-5623-a9f2-86d87629d660
-- title:
--   RectangleTilingsBottomPortStorage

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_87.hex_ca.Def_RectangleTilingsPhysicalPortStorage
import Definitions.hex_79.hex_2d.Def_RectangleTilingsBottomDensePortFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
import Definitions.hex_ba.hex_b8.Def_RectangleTilingsPhysicalPortPackets
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_b1.hex_b4.Def_RectangleTilingsOrientedCarrierTransfer
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
import Definitions.hex_9c.hex_93.Def_RectangleTilingsContactFamilyMovies
import Definitions.hex_eb.hex_73.Def_RectangleTilingsConstructedContactFamily
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Literal bottom absorption followed by actual sparse far storage. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours SparseContextTransport ParticleParking
open OrientedCarrierTransfer ConstructedContactFamily MultiDenseTransferChain SparseRelationRealization

namespace BottomPortStorage

theorem clearance_mono {ι : Type} {C c : ℕ} {base : HalfOpenLatticeBox 2}
    {T : Finset ι} {F : ι → HalfOpenLatticeBox 2}
    (h : BottomPortClearance C base T F) (hc : c ≤ C) : BottomPortClearance c base T F := by
  have hcast : (c : ℤ) ≤ C := Int.ofNat_le.mpr hc
  refine ⟨fun j => hcast.trans (h.baseThick j), h.nested,
    (fun p hp j => hcast.trans (h.portThick p hp j)),
    (fun p hp j => (h.lowerGap p hp j).imp id hcast.trans),
    (fun p hp j => (h.upperGap p hp j).imp id hcast.trans), ?_⟩
  intro p hp q hq hne
  obtain ⟨j, hj⟩ := h.separated p hp q hq hne
  exact ⟨j, hj.imp (fun hx => by omega) (fun hx => by omega)⟩

theorem macroGridBox_sizes_unique (F : HalfOpenLatticeBox 2) (a : ℕ) (ha : 0 < a)
    (sizes sizes' : Box 2) (h : F = macroGridBox F.lower a sizes)
    (h' : F = macroGridBox F.lower a sizes') : sizes = sizes' := by
  funext j
  apply PNat.coe_injective
  apply Nat.eq_of_mul_eq_mul_left ha
  apply Int.ofNat_inj.mp
  have he := congrArg (fun B : HalfOpenLatticeBox 2 => B.upper j) (h.symm.trans h')
  change F.lower j + ((a * (sizes j : ℕ) : ℕ) : ℤ) =
    F.lower j + ((a * (sizes' j : ℕ) : ℕ) : ℤ) at he
  exact add_left_cancel he

theorem empty_sparse (M : ℕ+) (base : HalfOpenLatticeBox 2) (a S g : ℕ) :
    IsSparse M base S g (Boundary.empty a) := by
  constructor <;> intro u hu <;> exact False.elim (Finset.notMem_empty u hu)

theorem empty_append_agrees {a : ℕ} (S : Boundary a)
    (hc : Disjoint (Boundary.empty a).footprints S.footprints) :
    S.Agrees ((Boundary.empty a).append S hc) := by
  refine ⟨by simp [Boundary.append, Boundary.empty], ?_⟩
  intro u _
  simp [Boundary.append, Boundary.empty]

theorem empty_stage_zero (P : Finset (Box 3)) (base : Finset (Site 2)) (a : ℕ) (start : ℤ) :
    PositiveBoundaryStage P base (Boundary.empty a) (Boundary.empty a) ∅ start 0 := by
  refine ⟨(by intro u hu; exact False.elim (Finset.notMem_empty u hu)),
    (by intro u hu; exact False.elim (Finset.notMem_empty u hu)), by simp,
    by simp [Boundary.empty_prefix], by simp, ?_⟩
  have he : tailPrismCells start 0 base = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hl, hu, _⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    omega
  simpa only [stageRegion, Boundary.empty_prefix, Boundary.empty_tail, Finset.empty_union,
    Finset.sdiff_empty, he] using FiniteRegionTiling.empty P

def workBound (upper padding M N : ℕ) : ℕ := upper + padding + M + 68 * N * M

theorem dispersal_budget_le (ports B N M : ℕ) (hN : ports * B ≤ N) :
    ports * (B * (28 * M)) + 40 * N * M ≤ 68 * N * M := by
  calc
    ports * (B * (28 * M)) + 40 * N * M = (ports * B) * (28 * M) + 40 * N * M := by ring
    _ ≤ N * (28 * M) + 40 * N * M := Nat.add_le_add_right (Nat.mul_le_mul_right _ hN) _
    _ = 68 * N * M := by ring

theorem height_lt_workBound {P : Finset (Box 3)} {M : ℕ+} {base : HalfOpenLatticeBox 2} {a : ℕ}
    (block : ProtectedPortBlock P M base a) (upper padding ports B N : ℕ)
    (hAbs : block.absorptionHeight < upper + padding + (M : ℕ))
    (hDisperse : block.dispersalHeight ≤ ports * (B * (28 * (M : ℕ))) + 40 * N * (M : ℕ))
    (hN : ports * B ≤ N) : block.height < workBound upper padding M N := by
  have hb := hDisperse.trans (dispersal_budget_le ports B N M hN)
  unfold ProtectedPortBlock.height workBound
  omega

end BottomPortStorage

/-- The original bottom holes generate an actual positive absorption
block, then genuine normalized sparse particles parked away from every
future forbidden footprint. The empty family has literal empty states. -/
theorem exists_bottomStoredPortBlock_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ bottomCutoff : ℕ, 0 < bottomCutoff ∧
      ∀ {ι κ : Type} (T : Finset ι) (F : ι → HalfOpenLatticeBox 2)
        (depth : ι → ℕ) (counts : ι → Box 2)
        (a C S B B₀ g N K W farGap upper padding : ℕ) (ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (forbidden : Finset κ) (O : κ → HalfOpenLatticeBox 2) (start : ℤ),
      let extent := workBudget B a (M : ℕ) g S B₀
      C₀ ≤ C → C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S → S ≤ farGap → a ≤ W → a ≤ B₀ →
      isolation N (M : ℕ) a a g ≤ (S : ℤ) → isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) →
      T.card * B ≤ N → bottomCutoff ≤ padding → Nat.ModEq (M : ℕ) a 1 →
      BottomPortClearance (max C bottomCutoff) base T F →
      (∀ p ∈ T, depth p ≤ upper) →
      (∀ p ∈ T, F p = macroGridBox (F p).lower a (counts p)) →
      (∀ p ∈ T, Fintype.card (Offset (counts p)) ≤ B) →
      (∀ p ∈ T, ∀ j, a * (counts p j : ℕ) ≤ B₀) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (F p).SeparatedBy (F q)
        (((S + 2 * (extent + C) : ℕ) : ℤ))) →
      (∀ j, ((2 * extent : ℕ) : ℤ) ≤ base.upper j - base.lower j) →
      forbidden.card ≤ K → (∀ t ∈ forbidden, ∀ j, (O t).upper j - (O t).lower j ≤ (W : ℤ)) →
      (∀ j, (ParticleParking.threshold K N W (M : ℕ) farGap : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (transportWidth 0 N a (M : ℕ) S g : ℤ) ≤ base.upper j - base.lower j) →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      ∃ (block : ProtectedPortBlock P M base a) (parked : Boundary a),
        block.input = Boundary.empty a ∧ block.start = start ∧
        block.holes = bottomPortHoles T F depth start ∧
        upper + padding ≤ block.absorptionHeight ∧ block.absorptionHeight < upper + padding + (M : ℕ) ∧
        block.dispersalHeight ≤ T.card * (B * (28 * (M : ℕ))) + 40 * N * (M : ℕ) ∧
        0 < block.height ∧
        block.height < upper + padding + (M : ℕ) + T.card * (B * (28 * (M : ℕ))) + 40 * N * (M : ℕ) ∧
        PhaseMatched (M : ℕ) block.parked parked ∧ IsSparse M base S g parked ∧
        parked.anchors.card ≤ N ∧
        (∀ x ∈ parked.anchors, ∀ t ∈ forbidden, (square a x).SeparatedBy (O t) (farGap : ℤ)) ∧
        (T = ∅ → parked = Boundary.empty a) := by
  classical
  obtain ⟨C₀, hC₀, hStore⟩ := exists_storeConstructedPhysicalPortBlock_uniform_threshold hP
  refine ⟨C₀, hC₀, ?_⟩
  intro M hM
  obtain ⟨bottomCutoff, hBottomCutoff, hBottom⟩ := hP.exists_bottomDensePortStage_three M hM
  refine ⟨bottomCutoff, hBottomCutoff, ?_⟩
  intro ι κ T F depth counts a C S B B₀ g N K W farGap upper padding ha base forbidden O start
  dsimp only
  intro hC hCM hCa hg hgS hSfar haW haB hIso hIsoLocal hN hPadding hPhase hClear hDepth hGrid
    hCount hWidth hSeparated hLocalRoom hK hO hRoom hWide hStart
  have hClearBottom := BottomPortStorage.clearance_mono hClear (le_max_right C bottomCutoff)
  have hClearC := BottomPortStorage.clearance_mono hClear (le_max_left C bottomCutoff)
  have hGridExists (p : ι) (hp : p ∈ T) (j : Fin 2) :
      ∃ n : ℕ, 0 < n ∧ (F p).upper j - (F p).lower j = ((a * n : ℕ) : ℤ) := by
    refine ⟨counts p j, (counts p j).property, ?_⟩
    rw [hGrid p hp]
    change (F p).lower j + ((a * (counts p j : ℕ) : ℕ) : ℤ) - (F p).lower j = _
    omega
  obtain ⟨H, sizes, active, hH, _, hLower, hUpper, hSizes, hAnchors, hHeights, _, hAbs, _⟩ :=
    hBottom base T F depth a ha start upper padding hPadding hPhase hStart hClearBottom hDepth hGridExists
  have hSizeEq (p : ι) (hp : p ∈ T) : sizes p = counts p :=
    BottomPortStorage.macroGridBox_sizes_unique (F p) a ha _ _ (hSizes p hp) (hGrid p hp)
  have hFamily : IsFamilyBoundary T (fun p => Boundary.ofMacroGrid (F p).lower a ha (sizes p) (depth p)) active :=
    ⟨hAnchors, fun p hp u hu => by simpa using hHeights p hp u hu⟩
  by_cases hEmpty : T = ∅
  · have hActive : active.Agrees (Boundary.empty a) := by
      refine ⟨by simpa [hEmpty] using hAnchors, ?_⟩
      intro u hu
      have hn : active.anchors = ∅ := by simpa [hEmpty] using hAnchors
      exact False.elim (Finset.notMem_empty u (hn ▸ hu))
    have hHoles : bottomPortHoles T F depth start = ∅ := by simp [bottomPortHoles, hEmpty]
    have hAbsEmpty : PositiveBoundaryStage P base.finsetCells (Boundary.empty a) (Boundary.empty a) ∅ start H := by
      rw [← hHoles]
      exact ParticleTransportStages.PositiveBoundaryStage.of_agrees hAbs ⟨rfl, fun _ _ => rfl⟩ hActive
    let block : ProtectedPortBlock P M base a :=
      { start := start
        absorptionHeight := H
        dispersalHeight := 0
        input := Boundary.empty a
        emitted := Boundary.empty a
        dispersalInput := Boundary.empty a
        parked := Boundary.empty a
        holes := ∅
        startPhase := hStart
        absorptionPeriod := hH
        dispersalPeriod := dvd_zero _
        absorption := hAbsEmpty
        dispersal := BottomPortStorage.empty_stage_zero P base.finsetCells a (start + (H : ℤ))
        matched := ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩ }
    refine ⟨block, Boundary.empty a, rfl, rfl, hHoles.symm, hLower, hUpper, by simp [block],
      ?_, ?_, ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩, BottomPortStorage.empty_sparse M base a S g,
      by simp [Boundary.empty], ?_, fun _ => rfl⟩
    · change 0 < H + 0
      omega
    · change H + 0 < _
      omega
    · intro x hx
      exact False.elim (Finset.notMem_empty x hx)
  · have hNonempty : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    letI : Nonempty ↥T := hNonempty.to_subtype
    let packet (p : ↥T) := fullPhysicalPortPacket (F p.val).lower a (sizes p.val) (fun _ => depth p.val)
    have hCarrier (p : ↥T) : (packet p).carrier a = F p.val := (hSizes p.val p.property).symm
    have hFullFamily : IsFamilyBoundary Finset.univ (fun p : ↥T => (packet p).boundary a ha) active := by
      have hf := (isFamilyBoundary_attach_iff T
        (fun p => Boundary.ofMacroGrid (F p).lower a ha (sizes p) (depth p)) active).mpr hFamily
      apply hf.congr_packets
      intro p _
      have he := fullPhysicalPortPacket_agrees_bottom (F p.val).lower a ha (sizes p.val) (depth p.val)
      exact ⟨he.1.symm, fun u hu => (he.2 u (he.1.symm ▸ hu)).symm⟩
    have hc : Disjoint (Boundary.empty a).footprints active.footprints := by rw [Boundary.empty_footprints]; simp
    have hAbsAppend := ParticleTransportStages.PositiveBoundaryStage.of_agrees hAbs
      (show (Boundary.empty a).Agrees (Boundary.empty a) from ⟨rfl, fun _ _ => rfl⟩)
      (BottomPortStorage.empty_append_agrees active hc)
    have hPacketCount (p : ↥T) : 0 < (packet p).occupied.card ∧ (packet p).occupied.card ≤ B := by
      change 0 < (Finset.univ : Finset (Offset (sizes p.val))).card ∧
        (Finset.univ : Finset (Offset (sizes p.val))).card ≤ B
      rw [Finset.card_univ, hSizeEq p.val p.property]
      exact ⟨Fintype.card_pos, hCount p.val p.property⟩
    have hContact (p : ↥T) : AmbientContact C base ((packet p).carrier a) := by
      rw [hCarrier p]
      exact ⟨hClearC.nested p.val p.property, hClearC.lowerGap p.val p.property, hClearC.upperGap p.val p.property⟩
    obtain ⟨block, parked, hInput, hBlockStart, hAbsHeight, hHoles, hDisperse, hMatched, hSparse, hParkCount, hAway⟩ :=
      hStore M hM a C S B B₀ g 0 N K W farGap ha base (fun p : ↥T => sizes p.val) packet
        (Boundary.empty a) active hc forbidden O start H (bottomPortHoles T F depth start)
        hC hCM hCa hg hgS hSfar haW haB (by simpa using hIso) hIsoLocal
        (by simpa only [Fintype.card_coe] using hN) (by simp [Boundary.empty]) hLocalRoom hClearC.baseThick
        hPacketCount
        (fun p j => by
          change a * (sizes p.val j : ℕ) ≤ B₀
          rw [hSizeEq p.val p.property]
          exact hWidth p.val p.property j)
        hContact
        (fun p q hpq => by rw [hCarrier p, hCarrier q]; exact hSeparated p.val p.property q.val q.property (fun he => hpq (Subtype.ext he)))
        (by intro p u hu; exact False.elim (Finset.notMem_empty u hu))
        (BottomPortStorage.empty_sparse M base a S g) hK hO
        (by intro u hu; exact False.elim (Finset.notMem_empty u hu))
        (by simpa using hRoom) hWide hFullFamily hStart hH hAbsAppend
    have hDisperse' : block.dispersalHeight ≤ T.card * (B * (28 * (M : ℕ))) + 40 * N * (M : ℕ) := by
      simpa only [Nat.add_zero, Fintype.card_coe] using hDisperse
    refine ⟨block, parked, hInput, hBlockStart, hHoles, hAbsHeight ▸ hLower, hAbsHeight ▸ hUpper,
      hDisperse', ?_, ?_, hMatched, hSparse, ?_, hAway, fun he => False.elim (hEmpty he)⟩
    · change 0 < block.absorptionHeight + block.dispersalHeight
      omega
    · change block.absorptionHeight + block.dispersalHeight < _
      omega
    · simpa only [Boundary.empty, Finset.card_empty, Nat.zero_add] using hParkCount

end ContinuousRectangleTilings


