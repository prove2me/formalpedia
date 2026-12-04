-- Prove2me | Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
-- name    : RectangleTilingsBoundedMacroHoleFiller
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:49:34.710035+00:00
-- url     : https://prove2.me/theorems/cbda5603-08e1-5b78-8aab-73a7cf5539ef
-- title:
--   RectangleTilingsBoundedMacroHoleFiller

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_6a.hex_16.Def_RectangleTilingsBoundedHoleSchedule
import Definitions.hex_d9.hex_dc.Def_RectangleTilingsCloseInductedPortSchedule
import Definitions.hex_06.hex_a5.Def_RectangleTilingsConstructedTerminalGather
import Definitions.hex_7d.hex_52.Def_RectangleTilingsConstructedSidePortBlock
import Definitions.hex_33.hex_f7.Def_RectangleTilingsBottomPortStorage
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_aa.hex_6b.Def_RectangleTilingsSparseParkedBoundaries
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_87.hex_63.Def_RectangleTilingsSidePortSchedule
import Definitions.hex_1c.hex_80.Def_RectangleTilingsSidePortPlacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
import Definitions.hex_5f.hex_b5.Def_RectangleTilingsPrescribedSparseChargeBridge
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_42.hex_21.Def_RectangleTilingsCornerTerminalStage
import Definitions.hex_eb.hex_73.Def_RectangleTilingsConstructedContactFamily
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission

/-! Positive filling of a three-dimensional box with bounded macro holes. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours SparseContextTransport ParticleParking
open SparseRelationRealization MultiDenseTransferChain ConstructedContactFamily BoundedHoleSchedule
open DenseDispersalStages ParticleRestGaps

/-- For a fixed count and macro-width catalogue, sufficiently large
separation and ambient dimensions yield a positive filling of the
actual zero-charge punctured box. The holes may touch any combination
of outer faces allowed by their bounded sizes. -/
theorem TwoAxisCondition.exists_boundedMacroHoleFiller_three_uniform_scale_aligned {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ A : ℕ, 0 < A ∧ ∀ a : ℕ, A ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ (K countBound : ℕ), 0 < K → (M : ℕ) ∣ K →
      ∀ bound : ℕ, ∃ margin gap width heightMin : ℕ, ∀ {ι : Type} [DecidableEq ι]
        (base : HalfOpenLatticeBox 2) (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
        (start : ℤ) (height : ℕ),
      (∀ j, (width : ℤ) ≤ base.upper j - base.lower j) → heightMin ≤ height →
      ports.card ≤ countBound → start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      Geometry a bound margin (gap : ℤ) start height base ports Q →
      (∀ p ∈ ports, ∀ j, ∃ n : ℕ+, (n : ℕ) ≤ K ∧
        (footprint (Q p)).upper j - (footprint (Q p)).lower j = ((a * (n : ℕ) : ℕ) : ℤ)) →
      finiteRegionCharge P (tailPrismCells start height base.finsetCells \ ports.biUnion (fun p => (Q p).finsetCells)) = 0 →
      FiniteRegionTiling P (tailPrismCells start height base.finsetCells \ ports.biUnion (fun p => (Q p).finsetCells)) := by
  classical
  obtain ⟨Cb₀, hCb₀, hBot⟩ := exists_bottomStoredPortBlock_uniform_threshold hP
  obtain ⟨Ce₀, _, hEvent⟩ := exists_constructedSidePortBlock_three hP
  obtain ⟨Ct₀, _, hTop⟩ := exists_constructedTerminalGather_three hP
  obtain ⟨Dcl, _, hClose⟩ := exists_fill_of_inductedPortSchedule_uniform_threshold hP
  let C := max Cb₀ (max Ce₀ Ct₀)
  let D := max C Dcl
  have hCbC : Cb₀ ≤ C := le_max_left _ _
  have hCeC : Ce₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCtC : Ct₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCd : C ≤ D := le_max_left _ _
  have hDcl : Dcl ≤ D := le_max_right _ _
  refine ⟨D, (hCb₀.trans_le hCbC).trans_le hCd, ?_⟩
  intro M hM hDM
  have hCM : C ≤ (M : ℕ) := hCd.trans hDM
  obtain ⟨Cb, _, hBot⟩ := hBot M hM
  obtain ⟨Ce, _, hEvent⟩ := hEvent M hM
  obtain ⟨Ct, _, hTop⟩ := hTop M hM
  obtain ⟨Ccl, _, _, hClose⟩ := hClose M hM
  let buf := max C Ce
  let botBuf := max C Cb
  let mesh := (M : ℕ) * (max C Ct + 1)
  have hMeshDiv : (M : ℕ) ∣ mesh := dvd_mul_right _ _
  have hCMesh : C ≤ mesh := by
    have h := Nat.mul_le_mul_right (max C Ct + 1) M.pos
    simp only [Nat.one_mul] at h
    exact (le_max_left _ _).trans ((Nat.le_succ _).trans h)
  have hTMesh : Ct ≤ mesh := by
    have h := Nat.mul_le_mul_right (max C Ct + 1) M.pos
    simp only [Nat.one_mul] at h
    exact (le_max_right _ _).trans ((Nat.le_succ _).trans h)
  let A := max mesh (max Ccl (max buf botBuf))
  have hPosA : 0 < A := ((hCb₀.trans_le hCbC).trans_le hCMesh).trans_le (le_max_left _ _)
  refine ⟨A, hPosA, ?_⟩
  intro a haA haM K countBound hK hKd bound
  let B := K * K
  let N := (countBound + 1) * B
  let stored := (countBound + 1) * N
  obtain ⟨L, J, hClose⟩ := hClose stored
  have ha : 0 < a := hPosA.trans_le haA
  have hma : mesh ≤ a := (le_max_left _ _).trans haA
  have hClA : Ccl ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans haA)
  have hBothA : max buf botBuf ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans haA)
  have hBufA : buf ≤ a := (le_max_left _ _).trans hBothA
  have hBotBufA : botBuf ≤ a := (le_max_right _ _).trans hBothA
  have hCa : C ≤ a := (le_max_left _ _).trans hBufA
  let B₀ := a * K
  have haB₀ : a ≤ B₀ := by
    simpa [B₀] using Nat.mul_le_mul_left a hK
  let g := 6 * max buf Ccl
  have hBufg : 6 * buf ≤ g := Nat.mul_le_mul_left _ (le_max_left _ _)
  have hClg : 6 * Ccl ≤ g := Nat.mul_le_mul_left _ (le_max_right _ _)
  have hCg : 6 * C ≤ g := (Nat.mul_le_mul_left _ (le_max_left C Ce)).trans hBufg
  let S := g + relationGap J a (M : ℕ) g + (isolation N (M : ℕ) a a g).toNat +
    (isolation (stored + N) (M : ℕ) a a g).toNat + (isolation (B + 1) (M : ℕ) B₀ a g).toNat
  have hgS : g ≤ S := by dsimp only [S]; omega
  have hRelS : relationGap J a (M : ℕ) g ≤ S := by dsimp only [S]; omega
  have hIsoBottom : isolation N (M : ℕ) a a g ≤ (S : ℤ) := by dsimp only [S]; omega
  have hIsoSide : isolation (stored + N) (M : ℕ) a a g ≤ (S : ℤ) := by dsimp only [S]; omega
  have hIsoLocal : isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) := by dsimp only [S]; omega
  let extent := workBudget B a (M : ℕ) g S B₀
  let farGap := S + extent + C + B₀
  have hSfar : S ≤ farGap := by dsimp only [farGap]; omega
  let protect := max mesh (S + 2 * (extent + C))
  let padding := max Cb (max Ce (2 * (M : ℕ)))
  have hBPad : Cb ≤ padding := le_max_left _ _
  have hEPad : Ce ≤ padding := (le_max_left _ _).trans (le_max_right _ _)
  have hMPad : 2 * (M : ℕ) ≤ padding := (le_max_right _ _).trans (le_max_right _ _)
  let budget := (countBound + stored) * (B * (28 * (M : ℕ))) + 40 * N * (M : ℕ)
  let work : ℕ → ℕ := fun _ => budget
  let beforeBudget := BottomPortStorage.workBound bound padding (M : ℕ) N
  let afterBudget := Ct + bound + (M : ℕ) + N * (28 * (M : ℕ)) + bridgeHeightBudget M L J
  let scheduleBudget := sidePortWorkBound M bound padding work countBound
  let margin := beforeBudget + afterBudget + scheduleBudget + mesh + buf + botBuf
  let gap := eventClusterHullBound bound padding M (fun d => work d + M) countBound + 1 +
    (S + 2 * (extent + C) + 2 * B₀) + (2 * B₀ + max protect (6 * mesh)) + 6 * botBuf
  let capWidth := cornerTerminalWidth countBound M a K mesh protect
  let bottomParking := ParticleParking.threshold countBound N B₀ (M : ℕ) farGap
  let sideParking := ParticleParking.threshold (countBound + stored) N B₀ (M : ℕ) farGap
  let transBottom := transportWidth 0 N a (M : ℕ) S g
  let transSide := transportWidth stored N a (M : ℕ) S g
  let bridgeWidth := chargeBridgeWidth J a (M : ℕ) g
  let width := 2 * extent + buf + botBuf + (2 * B₀ + 2 * buf) + capWidth + bottomParking +
    sideParking + transBottom + transSide + bridgeWidth
  let heightMin := bound + 1 + beforeBudget + afterBudget
  refine ⟨margin, gap, width, heightMin, ?_⟩
  intro ι inst base ports Q start height hWidth hHeight hCount hStart hGeom hMacro hZero
  let F (p : ι) := footprint (Q p)
  let level (p : ι) := (Q p).lower 0
  let dep (p : ι) := depth (Q p)
  let bot := bottomPorts ports Q start
  let top := topPorts ports Q (start + (height : ℤ))
  let events := interiorPorts ports Q start (start + (height : ℤ))
  have hHeight' : bound < height := by dsimp only [heightMin] at hHeight; omega
  have hLayerBudget : beforeBudget + afterBudget ≤ height := by dsimp only [heightMin] at hHeight; omega
  have hBeforeMargin : beforeBudget + scheduleBudget ≤ margin := by dsimp only [margin]; omega
  have hAfterMargin : afterBudget + scheduleBudget ≤ margin := by dsimp only [margin]; omega
  have hWidthL (v : ℕ) (hv : v ≤ width) (j : Fin 2) : (v : ℤ) ≤ base.upper j - base.lower j :=
    (Int.ofNat_le.mpr hv).trans (hWidth j)
  have hWidthExtent := hWidthL (2 * extent) (by dsimp only [width]; omega)
  have hWidthBuf := hWidthL buf (by dsimp only [width]; omega)
  have hWidthC : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j :=
    hWidthL C ((le_max_left C Ce).trans (by dsimp only [width]; omega))
  have hPCount (U : Finset ι) (hU : U ⊆ ports) : U.card * B ≤ N :=
    Nat.mul_le_mul_right _ ((Finset.card_le_card hU).trans (hCount.trans (Nat.le_succ _)))
  have hGapNN : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  have hFWidth (p : ι) (hp : p ∈ ports) (j : Fin 2) :
      (F p).upper j - (F p).lower j ≤ (B₀ : ℤ) := by
    obtain ⟨n, hn, he⟩ := hMacro p hp j
    rw [he]
    exact_mod_cast Nat.mul_le_mul_left a hn
  have hFShape (p : ι) (hp : p ∈ ports) (j : Fin 2) :
      ∃ n : ℕ, n ≤ K ∧ (F p).upper j - (F p).lower j = ((a * n : ℕ) : ℤ) := by
    obtain ⟨n, hn, he⟩ := hMacro p hp j
    exact ⟨↑n, hn, he⟩
  have hBotSub : bot ⊆ ports := fun _ hp => (mem_bottomPorts.mp hp).1
  have hTopSub : top ⊆ ports := fun _ hp => (mem_topPorts.mp hp).1
  have hEventsSub : events ⊆ ports := fun _ hp => (mem_interiorPorts.mp hp).1
  have hBotCount := (Finset.card_le_card hBotSub).trans hCount
  have hTopCount := (Finset.card_le_card hTopSub).trans hCount
  choose sizes hsizes hside using hMacro
  let counts (p : ι) : Box 2 := if hp : p ∈ ports then sizes p hp else fun _ => 1
  have hCounts (p : ι) (hp : p ∈ ports) (j : Fin 2) : (counts p j : ℕ) ≤ K := by
    simpa only [counts, dif_pos hp] using hsizes p hp j
  have hGrid (p : ι) (hp : p ∈ ports) : F p = macroGridBox (F p).lower a (counts p) := by
    refine HalfOpenLatticeBox.ext rfl (funext fun j => ?_)
    change (F p).upper j = (F p).lower j + ((a * (counts p j : ℕ) : ℕ) : ℤ)
    have he : (F p).upper j - (F p).lower j = ((a * (counts p j : ℕ) : ℕ) : ℤ) := by
      simpa only [counts, dif_pos hp] using hside p hp j
    omega
  have hCapacity (p : ι) (hp : p ∈ ports) : Fintype.card (Offset (counts p)) ≤ B := by
    simp only [Offset, Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two]
    exact Nat.mul_le_mul (hCounts p hp 0) (hCounts p hp 1)
  have hCountWidth (p : ι) (hp : p ∈ ports) (j : Fin 2) : a * (counts p j : ℕ) ≤ B₀ :=
    Nat.mul_le_mul_left _ (hCounts p hp j)
  have hNormal (p : ι) (hp : p ∈ ports) : (Q p).lower 0 < (Q p).upper 0 := by
    have ht := hGeom.thick p hp 0
    omega
  have hGeomBot : Geometry botBuf bound margin (gap : ℤ) start height base ports Q :=
    ⟨hGeom.nested, fun p hp j => (Int.ofNat_le.mpr hBotBufA).trans (hGeom.thick p hp j),
      hGeom.bounded, hGeom.lowerGap, hGeom.upperGap, hGeom.separated⟩
  have hBotClear := hGeomBot.bottom_clearance
    (hCb₀.trans_le (hCbC.trans (le_max_left C Cb))) (by dsimp only [margin]; omega)
    (by dsimp only [gap]; omega) (hWidthL botBuf (by dsimp only [width]; omega))
  have hBotSep (p : ι) (hp : p ∈ bot) (q : ι) (hq : q ∈ bot) (hpq : p ≠ q) :
      (F p).SeparatedBy (F q) ((S + 2 * (extent + C) : ℕ) : ℤ) := by
    obtain ⟨hp', hl⟩ := mem_bottomPorts.mp hp
    obtain ⟨hq', hr⟩ := mem_bottomPorts.mp hq
    exact (footprint_separated_of_same_lower (hGeom.separated p hp' q hq' hpq) hGapNN
      (hNormal p hp') (hNormal q hq') (hl.trans hr.symm)).lower_gap (by dsimp only [gap]; omega)
  obtain ⟨bottom, parked, hInput, hBottomStart, hBottomHoles, _, hAbsBottom, hDispBottom, _, _,
      hStoredPhase, hSparseStored, hStoredCount, hStoredAway, _⟩ :=
    hBot bot F dep counts a C S B B₀ g N countBound B₀ farGap bound padding ha base ports F start
      hCbC hCM hCa hCg hgS hSfar haB₀ haB₀ hIsoBottom hIsoLocal (hPCount bot hBotSub) hBPad haM
      hBotClear (fun p hp => hGeom.depth_le p (hBotSub hp)) (fun p hp => hGrid p (hBotSub hp))
      (fun p hp => hCapacity p (hBotSub hp)) (fun p hp => hCountWidth p (hBotSub hp))
      hBotSep hWidthExtent hCount hFWidth (hWidthL bottomParking (by dsimp only [width]; omega))
      (hWidthL transBottom (by dsimp only [width]; omega)) hStart
  have hBottomFinish : bottom.finish ≤ start + (beforeBudget : ℤ) := by
    have hh := BottomPortStorage.height_lt_workBound bottom bound padding bot.card B N
      hAbsBottom hDispBottom (hPCount bot hBotSub)
    change bottom.height < beforeBudget at hh
    rw [ProtectedPortBlock.finish, hBottomStart]
    omega
  have hFootLo (c : ℕ) (hc : c ≤ margin) (p : ι) (hp : p ∈ ports) (j : Fin 2) :
      (F p).lower j = base.lower j ∨ (c : ℤ) ≤ (F p).lower j - base.lower j :=
    (hGeom.footprint_lowerGap p hp j).imp id (fun hj => (Int.ofNat_le.mpr hc).trans hj)
  have hFootHi (c : ℕ) (hc : c ≤ margin) (p : ι) (hp : p ∈ ports) (j : Fin 2) :
      (F p).upper j = base.upper j ∨ (c : ℤ) ≤ base.upper j - (F p).upper j :=
    (hGeom.footprint_upperGap p hp j).imp id (fun hj => (Int.ofNat_le.mpr hc).trans hj)
  have hMeshMargin : mesh ≤ margin := by dsimp only [margin]; omega
  have hBufMargin : buf ≤ margin := by dsimp only [margin]; omega
  have hTopSep (p : ι) (hp : p ∈ top) (q : ι) (hq : q ∈ top) (hpq : p ≠ q) :
      (F p).SeparatedBy (F q) (2 * ((a * K : ℕ) : ℤ) + (max protect (6 * mesh) : ℕ)) := by
    obtain ⟨hp', hu⟩ := mem_topPorts.mp hp
    obtain ⟨hq', hv⟩ := mem_topPorts.mp hq
    exact (footprint_separated_of_same_upper (hGeom.separated p hp' q hq' hpq) hGapNN
      (hNormal p hp') (hNormal q hq') (hu.trans hv.symm)).lower_gap (by dsimp only [gap, B₀]; omega)
  obtain ⟨t, G, target, gatherIn, mid, capIn, _, ht, htTotal, htDiv, hGDiv, _, hGBound,
    hTargetCount, hTargetSparse, hTargetPhase, hCapPhase, hGather, hCap⟩ :=
    hTop top base F dep a C mesh K countBound bound S B B₀ g ha start height
      hCtC hCM hCMesh hTMesh hma hMeshDiv hK hKd le_rfl le_rfl hCg hgS hIsoLocal haM hTopCount
      hWidthExtent hWidthC (hWidthL capWidth (by dsimp only [width]; omega))
      (fun p hp => hGeom.footprint_nested p (hTopSub hp)) (fun p hp => hFShape p (hTopSub hp))
      (fun p hp => hFootLo mesh hMeshMargin p (hTopSub hp))
      (fun p hp => hFootHi mesh hMeshMargin p (hTopSub hp)) hTopSep
      (fun p hp => hGeom.depth_le p (hTopSub hp)) hStart (by dsimp only [afterBudget] at hLayerBudget; omega)
  have hTopN : (top.card + 1) * B ≤ N := Nat.mul_le_mul_right _ (Nat.succ_le_succ hTopCount)
  have hGWork : G ≤ N * (28 * (M : ℕ)) := by
    refine hGBound.trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hTopN
  have hAfterWork : t + G + bridgeHeightBudget M L J ≤ afterBudget := by
    dsimp only [afterBudget]
    omega
  let before := height - t - G
  have hTsum : before + G = height - t := by dsimp only [before]; omega
  have hTotal : before + G + t = height := by omega
  have hBeforeDiv : (M : ℕ) ∣ before := Nat.dvd_sub htDiv hGDiv
  have hBottomBridge : bottom.finish + (bridgeHeightBudget M L J : ℤ) ≤ start + (before : ℤ) := by omega
  have hWorkMono : Monotone work := fun _ _ _ => le_rfl
  have hScheduleBudget : sidePortWorkBound M bound padding work ports.card ≤ scheduleBudget :=
    sidePortWorkBound_mono M bound padding work hWorkMono hCount
  obtain ⟨clusters, ordered, hPart, hClusters, hNodup, hOrder, hChron, _, hBand⟩ :=
    hGeom.exists_buffered_interiorSchedule M padding work hWorkMono beforeBudget afterBudget
      hLayerBudget (by omega) (by omega)
  let hull (T : Finset ι) := eventPhysicalHull (fun p => sidePortEvent (level p) (dep p)) T
  let band (T : Finset ι) := sidePortWorkInterval M padding work (hull T)
  let absorption (T : Finset ι) := sidePortAbsorptionInterval M padding (hull T)
  have hLength : ordered.length ≤ countBound := by
    have hCard : ordered.toFinset.card = ordered.length := List.toFinset_card_of_nodup hNodup
    rw [hOrder] at hCard
    omega
  let away (old : Boundary a) :=
    ∀ u ∈ old.anchors, ∀ p ∈ ports, (square a u).SeparatedBy (F p) (farGap : ℤ)
  let ready (j : ℕ) (old : Boundary a) := IsSparse M base S g (old.normalizeHeights M) ∧
    old.anchors.card ≤ (j + 1) * N ∧ j ≤ ordered.length ∧ away old
  have hStoredAnchors : bottom.parked.anchors = parked.anchors := hStoredPhase.1
  have hReady : ready 0 bottom.parked := by
    refine ⟨Boundary_normalized_isSparse _ ?_ ?_, ?_, Nat.zero_le _, ?_⟩
    · rw [hStoredAnchors]
      exact hSparseStored.margin
    · rw [hStoredAnchors]
      exact hSparseStored.separated
    · rw [hStoredAnchors, Nat.zero_add, Nat.one_mul]
      exact hStoredCount
    · change ∀ u ∈ bottom.parked.anchors, ∀ p ∈ ports, _
      rw [hStoredAnchors]
      exact hStoredAway
  have hState (j : ℕ) (old : Boundary a) (ho : ready j old) :
      IsSparse M base S g (old.normalizeHeights M) ∧ old.anchors.card ≤ stored :=
    ⟨ho.1, ho.2.1.trans (Nat.mul_le_mul_right N (Nat.succ_le_succ (ho.2.2.1.trans hLength)))⟩
  have hEarliest (T : Finset ι) (hT : T ∈ clusters) : bottom.finish ≤ (band T).lower :=
    hBottomFinish.trans (hBand T hT).2.1
  have hBandBridge (T : Finset ι) (hT : T ∈ clusters) :
      (band T).upper + (bridgeHeightBudget M L J : ℤ) ≤ start + (before : ℤ) := by
    have hz : (band T).upper + (afterBudget : ℤ) ≤ start + (height : ℤ) := (hBand T hT).2.2.1
    omega
  have hAdvance (j : ℕ) (hj : j < ordered.length) (old : Boundary a) (ho : ready j old) :
      let T := ordered.getD j ∅
      ∃ block : ProtectedPortBlock P M base a,
        block.start = (absorption T).lower ∧ block.absorptionHeight = (absorption T).width ∧
        block.dispersalHeight ≤ work (hull T).width ∧ block.holes = absoluteSidePortHoles T F level dep ∧
        PhaseMatched (M : ℕ) old block.input ∧ ready (j + 1) block.parked := by
    let T := ordered.getD j ∅
    have hTc : T ∈ clusters := by
      change ordered.getD j ∅ ∈ clusters
      rw [← hOrder, List.getD_eq_getElem _ _ hj]
      exact List.mem_toFinset.mpr (List.getElem_mem hj)
    have hTSub : T ⊆ ports := (hPart.members_subset hTc).trans hEventsSub
    have hTCount := (Finset.card_le_card hTSub).trans hCount
    have hHullBound : (hull T).width ≤ eventClusterHullBound bound padding M
        (fun d => work d + M) countBound :=
      (hBand T hTc).2.2.2.2.2.trans
        (eventClusterHullBound_mono bound padding M (fun d => work d + M) hCount)
    have hHullGap : ((hull T).width : ℤ) < (gap : ℤ) := by
      dsimp only [gap]
      omega
    have hSideSep (p : ι) (hp : p ∈ T) (q : ι) (hq : q ∈ T) (hpq : p ≠ q) :
        sourceWindowsClear (gap : ℤ) (tailPrismBox (level p) (dep p) (F p))
          (tailPrismBox (level q) (dep q) (F q)) := by
      change sourceWindowsClear (gap : ℤ) (tailPrismBox ((Q p).lower 0) (depth (Q p)) (footprint (Q p)))
        (tailPrismBox ((Q q).lower 0) (depth (Q q)) (footprint (Q q)))
      rw [prism_eq (Q p) (hNormal p (hTSub hp)).le, prism_eq (Q q) (hNormal q (hTSub hq)).le]
      exact hGeom.separated p (hTSub hp) q (hTSub hq) hpq
    have hOldClear (p : ι) (hp : p ∈ T) (u : Site 2) (hu : u ∈ old.anchors) :
        (F p).SeparatedBy (square a u) ((S + extent + C + a * K : ℕ) : ℤ) := by
      obtain ⟨i, hi⟩ := ho.2.2.2 u hu p (hTSub hp)
      exact ⟨i, hi.symm⟩
    have hSideWidth (i : Fin 2) :
        2 * ((a * K : ℕ) : ℤ) + 2 * (buf : ℤ) ≤ base.upper i - base.lower i := by
      have hw := hWidthL (2 * B₀ + 2 * buf) (by dsimp only [width]; omega) i
      dsimp only [B₀] at hw
      omega
    have hLocalGap : S + 2 * (extent + C) + 2 * B₀ ≤ gap := by dsimp only [gap]; omega
    obtain ⟨block, hs, hh, hHoles, hWork, hMatch, hSparse, hCards, hAway⟩ :=
      hEvent T base F level dep a C K padding S B B₀ g stored N countBound B₀ farGap ha hK
        old ports F (gap : ℤ) hCeC hCM hBufA hEPad hMPad haM hKd le_rfl le_rfl hBufg hgS hSfar haB₀
        hIsoSide hIsoLocal (hPart.nonempty T hTc) (hPCount T hTSub) (hState j old ho).2
        hWidthExtent hWidthBuf hSideWidth (fun p hp => hGeom.footprint_nested p (hTSub hp))
        (fun p hp => hFShape p (hTSub hp)) (fun p hp => hFootLo buf hBufMargin p (hTSub hp))
        (fun p hp => hFootHi buf hBufMargin p (hTSub hp)) hHullGap
        (Int.ofNat_le.mpr hLocalGap) hSideSep hOldClear ho.1 hCount hFWidth ho.2.2.2
        (hWidthL sideParking (by dsimp only [width]; omega))
        (hWidthL transSide (by dsimp only [width]; omega))
    refine ⟨block, hs, hh, ?_, hHoles, hMatch, hSparse, ?_, hj, hAway⟩
    · refine hWork.trans ?_
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hTCount stored)) _
    · refine hCards.trans ?_
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right ho.2.1 N
  let topHoles := terminalTopHoles start height top (fun p => (F p).finsetCells) dep
  have hTopStart : start + ((height - t : ℕ) : ℤ) = bottom.start + ((before + G : ℕ) : ℤ) := by
    rw [hBottomStart, hTsum]
  have hGatherStart : start + ((height - t : ℕ) : ℤ) - (G : ℤ) = bottom.start + (before : ℤ) := by
    rw [hBottomStart]
    omega
  have hGather' : PositiveBoundaryStage P base.finsetCells gatherIn mid ∅
      (bottom.start + (before : ℤ)) G := hGatherStart ▸ hGather
  have hCap' : PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) topHoles
      (bottom.start + ((before + G : ℕ) : ℤ)) t := hTopStart ▸ hCap
  have hHoles : (bottom.holes ∪ absoluteSidePortHoles events F level dep) ∪ topHoles =
      ports.biUnion (fun p => (Q p).finsetCells) := by
    rw [hBottomHoles]
    exact hGeom.physical_union
  have hZero' : finiteRegionCharge P (tailPrismCells bottom.start (before + G + t) base.finsetCells \
      ((bottom.holes ∪ absoluteSidePortHoles events F level dep) ∪ topHoles)) = 0 := by
    simpa only [hBottomStart, hTotal, hHoles] using hZero
  have hFill := hClose a g S ha base bottom events clusters ordered F level dep padding work ready
    before G t target gatherIn mid capIn topHoles (hDcl.trans hDM) hClA haM hClg hRelS
    (hWidthL bridgeWidth (by dsimp only [width]; omega)) hInput hPart hOrder hChron hEarliest
    (hBottomStart.symm ▸ hBottomBridge) (fun T hT => hBottomStart.symm ▸ hBandBridge T hT)
    hReady hState hAdvance hBeforeDiv hGDiv (hTargetCount.trans (hTopN.trans (by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right N (Nat.succ_le_succ (Nat.zero_le countBound)))))
    hTargetSparse hTargetPhase hGather' hCapPhase hCap' hZero'
  simpa only [hBottomStart, hTotal, hHoles] using hFill

/-- The same bounds apply at an arbitrary integer normal origin. -/
theorem TwoAxisCondition.exists_boundedMacroHoleFiller_three_uniform_scale {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ A : ℕ, 0 < A ∧ ∀ a : ℕ, A ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ (K countBound : ℕ), 0 < K → (M : ℕ) ∣ K →
      ∀ bound : ℕ, ∃ margin gap width heightMin : ℕ, ∀ {ι : Type} [DecidableEq ι]
        (base : HalfOpenLatticeBox 2) (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
        (start : ℤ) (height : ℕ),
      (∀ j, (width : ℤ) ≤ base.upper j - base.lower j) → heightMin ≤ height →
      ports.card ≤ countBound → Geometry a bound margin (gap : ℤ) start height base ports Q →
      (∀ p ∈ ports, ∀ j, ∃ n : ℕ+, (n : ℕ) ≤ K ∧
        (footprint (Q p)).upper j - (footprint (Q p)).lower j = ((a * (n : ℕ) : ℕ) : ℤ)) →
      finiteRegionCharge P (tailPrismCells start height base.finsetCells \ ports.biUnion (fun p => (Q p).finsetCells)) = 0 →
      FiniteRegionTiling P (tailPrismCells start height base.finsetCells \ ports.biUnion (fun p => (Q p).finsetCells)) := by
  obtain ⟨D, hD, h⟩ := hP.exists_boundedMacroHoleFiller_three_uniform_scale_aligned
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨A, hA, h⟩ := h M hM hDM
  refine ⟨A, hA, fun a ha haM K countBound hK hKd bound => ?_⟩
  obtain ⟨margin, gap, width, heightMin, h⟩ := h a ha haM K countBound hK hKd bound
  refine ⟨margin, gap, width, heightMin, ?_⟩
  intro ι inst base ports Q start height hWidth hHeight hCount hGeometry hMacro hCharge
  apply (tiling_normalize_iff P ports Q start height base).mp
  refine h base ports (fun p => (Q p).translate (normalShift (-start))) 0 height hWidth hHeight
    hCount (Int.ModEq.refl 0) hGeometry.normalize_start ?_ ?_
  · simpa only [footprint_translate_normal] using hMacro
  · rw [punctured_region_normalize, finiteRegionCharge_translate_image, hCharge, mul_zero]





end ContinuousRectangleTilings


