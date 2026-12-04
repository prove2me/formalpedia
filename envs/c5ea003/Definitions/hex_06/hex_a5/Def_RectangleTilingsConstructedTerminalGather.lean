-- Prove2me | Definitions.hex_06.hex_a5.Def_RectangleTilingsConstructedTerminalGather
-- name    : RectangleTilingsConstructedTerminalGather
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:47:07.309005+00:00
-- url     : https://prove2.me/theorems/06a5e63a-84fc-507e-a92d-c4a8701e6788
-- title:
--   RectangleTilingsConstructedTerminalGather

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
import Mathlib.Data.Nat.Find
import Definitions.hex_aa.hex_6b.Def_RectangleTilingsSparseParkedBoundaries
import Definitions.hex_26.hex_e2.Def_RectangleTilingsContactFamilyPassive
import Definitions.hex_ba.hex_b8.Def_RectangleTilingsPhysicalPortPackets
import Definitions.hex_42.hex_21.Def_RectangleTilingsCornerTerminalStage
import Definitions.hex_fe.hex_73.Def_RectangleTilingsTerminalDensePackets
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
import Definitions.hex_22.hex_e9.Def_RectangleTilingsTerminalCapFromPorts
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_b1.hex_b4.Def_RectangleTilingsOrientedCarrierTransfer
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_9c.hex_93.Def_RectangleTilingsContactFamilyMovies
import Definitions.hex_eb.hex_73.Def_RectangleTilingsConstructedContactFamily
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Build the entire top gather at the literal terminal cap. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours SparseContextTransport
open ConstructedContactFamily OrientedCarrierTransfer MultiDenseTransferChain
open SparseRelationRealization RealizedParticleReplacement

/-- Allocate both the cap and the actual clipped gathering work. The
cap cuts and protected top holes keep their original coordinates. -/
theorem exists_constructedTerminalGather_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∃ cutoff : ℕ, 0 < cutoff ∧
      ∀ {ι : Type} (T : Finset ι) (base : HalfOpenLatticeBox 2) (F : ι → HalfOpenLatticeBox 2)
        (depth : ι → ℕ) (a C mesh K N maxDepth S B B₀ g : ℕ) (ha : 0 < a)
        (start : ℤ) (total : ℕ),
      let extent := workBudget B a (M : ℕ) g S B₀
      let protect := max mesh (S + 2 * (extent + C))
      C₀ ≤ C → C ≤ (M : ℕ) → C ≤ mesh → cutoff ≤ mesh → mesh ≤ a → (M : ℕ) ∣ mesh →
      0 < K → (M : ℕ) ∣ K → K * K ≤ B → a * K ≤ B₀ →
      6 * C ≤ g → g ≤ S → isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) →
      Nat.ModEq (M : ℕ) a 1 → T.card ≤ N →
      (∀ j, ((2 * extent : ℕ) : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (C : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (cornerTerminalWidth N M a K mesh protect : ℤ) ≤ base.upper j - base.lower j) →
      (∀ p ∈ T, (F p).IsNestedIn base) →
      (∀ p ∈ T, ∀ j, ∃ n : ℕ, n ≤ K ∧ (F p).upper j - (F p).lower j = ((a * n : ℕ) : ℤ)) →
      (∀ p ∈ T, ∀ j, (F p).lower j = base.lower j ∨ (mesh : ℤ) ≤ (F p).lower j - base.lower j) →
      (∀ p ∈ T, ∀ j, (F p).upper j = base.upper j ∨ (mesh : ℤ) ≤ base.upper j - (F p).upper j) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (F p).SeparatedBy (F q)
        (2 * ((a * K : ℕ) : ℤ) + (max protect (6 * mesh) : ℕ))) →
      (∀ p ∈ T, depth p ≤ maxDepth) →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] → cutoff + maxDepth + (M : ℕ) ≤ total →
      ∃ (t G : ℕ) (target gatherIn mid capIn : Boundary a),
        let capStart := start + ((total - t : ℕ) : ℤ)
        let holes := terminalTopHoles start total T (fun p => (F p).finsetCells) depth
        cutoff + maxDepth ≤ t ∧ t < cutoff + maxDepth + (M : ℕ) ∧ t ≤ total ∧ (M : ℕ) ∣ total - t ∧
        (M : ℕ) ∣ G ∧ 0 < G ∧ G ≤ (T.card + 1) * (B * (28 * (M : ℕ))) ∧
        target.anchors.card ≤ (T.card + 1) * B ∧ IsSparse M base S g target ∧
        PhaseMatched (M : ℕ) target gatherIn ∧ PhaseMatched (M : ℕ) mid capIn ∧
        PositiveBoundaryStage P base.finsetCells gatherIn mid ∅ (capStart - (G : ℤ)) G ∧
        PositiveBoundaryStage P base.finsetCells capIn (Boundary.empty a) holes capStart t := by
  classical
  obtain ⟨Cl, hCl, hLayout⟩ := exists_contactFamilyLayout_uniform_threshold hP
  obtain ⟨Cg, _, hMovie⟩ := exists_contactFamily_movies_matched_uniform_threshold hP
  let C₀ := max Cl Cg
  have hLC : Cl ≤ C₀ := le_max_left _ _
  have hGC : Cg ≤ C₀ := le_max_right _ _
  refine ⟨C₀, hCl.trans_le hLC, fun M hM => ?_⟩
  obtain ⟨cutoff, hCutoff, hCap⟩ := hP.exists_cornerTerminalStage_three M hM
  refine ⟨cutoff, hCutoff, ?_⟩
  intro ι T base F depth a C mesh K N maxDepth S B B₀ g ha start total
  dsimp only
  intro hC hCM hCmesh hMesh hma hMd hK hKd hCounts hAB₀ hg hgS hIso haM hN hRoom hBase hWidth
    hF hFSize hLo hHi hSep hDepth hStart hTotal
  let extent := workBudget B a (M : ℕ) g S B₀
  let protect := max mesh (S + 2 * (extent + C))
  obtain ⟨t, Q, H, sizes, capIn, ht, htMax, htTotal, htDiv, hQB, hHF, hQSize, hHSize,
    hAvoid, hHSep, hQMargin, hHMargin, hHosts, hCapAnchors, hCapTypes, _, _, hCapStage, _⟩ :=
    hCap T base F depth a mesh protect K N maxDepth ha hMesh hma (le_max_left _ _) hMd hK hKd
      haM hN hWidth hF hFSize hLo hHi hSep hDepth start total hStart hTotal
  let host := terminalFamilyHost (T := T) Q H
  let foot := terminalFamilyFoot (T := T) (fun p => (F p).finsetCells)
  let dep := terminalFamilyDepth (T := T) depth
  let packet (p : Option ↥T) := fullPhysicalPortPacket (host p).lower a (sizes p)
    (fun u => terminalMacroType (foot p) t (dep p) (square a u))
  have hCarrier (p : Option ↥T) : (packet p).carrier a = host p := (hHosts p).symm
  have hMW : (M : ℕ) ≤ K := Nat.le_of_dvd hK hKd
  have hUpper (p : Option ↥T) (j : Fin 2) : (host p).upper j - (host p).lower j ≤ ((a * K : ℕ) : ℤ) := by
    cases p with
    | none =>
      obtain ⟨n, _, hn, he⟩ := hQSize j
      change Q.upper j - Q.lower j ≤ _
      rw [he]
      exact_mod_cast Nat.mul_le_mul_left a (hn.trans hMW)
    | some p => exact (hHSize p.val p.property j).le
  have hSides (p : Option ↥T) (j : Fin 2) : a * (sizes p j : ℕ) ≤ a * K := by
    have hs := congrArg (fun W : HalfOpenLatticeBox 2 => W.upper j - W.lower j) (hHosts p)
    have hActual : (host p).upper j - (host p).lower j = ((a * (sizes p j : ℕ) : ℕ) : ℤ) := by
      simpa [macroGridBox, runGeometryBox] using hs
    exact_mod_cast hActual.symm.le.trans (hUpper p j)
  have hCount (p : Option ↥T) : 0 < (packet p).occupied.card ∧ (packet p).occupied.card ≤ B := by
    change 0 < (Finset.univ : Finset (Offset (sizes p))).card ∧ (Finset.univ : Finset (Offset (sizes p))).card ≤ B
    rw [Finset.card_univ]
    have hSize (j : Fin 2) : (sizes p j : ℕ) ≤ K := Nat.le_of_mul_le_mul_left (hSides p j) ha
    constructor
    · apply Fintype.card_pos_iff.mpr
      exact ⟨fun j => ⟨0, (sizes p j).pos⟩⟩
    · simp only [Offset, Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two]
      exact (Nat.mul_le_mul (hSize 0) (hSize 1)).trans hCounts
  have hCc : (C : ℤ) ≤ mesh := Int.ofNat_le.mpr hCmesh
  have hContact (p : Option ↥T) : AmbientContact C base ((packet p).carrier a) := by
    rw [hCarrier p]
    cases p with
    | none => exact ⟨hQB, fun j => Or.inr (hCc.trans (hQMargin j).1),
        fun j => Or.inr (hCc.trans (hQMargin j).2)⟩
    | some p => exact ⟨(hHF p.val p.property).2,
        fun j => (hHMargin p.val p.property j).1.imp id hCc.trans,
        fun j => (hHMargin p.val p.property j).2.imp id hCc.trans⟩
  have hProtect : (((S + 2 * (extent + C) : ℕ)) : ℤ) ≤ protect := Int.ofNat_le.mpr (le_max_right _ _)
  have hQSep (p : ↥T) : Q.SeparatedBy (H p.val) (protect : ℤ) := by
    refine ⟨0, ?_⟩
    exact (hAvoid p.val p.property 0).symm
  have hRooms (p q : Option ↥T) (hne : p ≠ q) :
      ((packet p).carrier a).SeparatedBy ((packet q).carrier a) (((S + 2 * (extent + C) : ℕ)) : ℤ) := by
    rw [hCarrier p, hCarrier q]
    cases p with
    | none =>
      cases q with
      | none => exact (hne rfl).elim
      | some q => exact (hQSep q).lower_gap hProtect
    | some p =>
      cases q with
      | none =>
        obtain ⟨k, hk⟩ := (hQSep p).lower_gap hProtect
        exact ⟨k, hk.symm⟩
      | some q =>
        exact (hHSep p.val p.property q.val q.property (fun h => hne (congrArg some (Subtype.ext h)))).lower_gap
          (hProtect.trans (Int.ofNat_le.mpr (le_max_left _ _)))
  have haB : a ≤ B₀ := (by simpa using Nat.mul_le_mul_left a hK : a ≤ a * K).trans hAB₀
  obtain ⟨L, hMatch, _, _, hPark, _⟩ := hLayout M hM sizes packet base a C g S B B₀ ha (hLC.trans hC)
    hCM (hCmesh.trans hma) hg hgS hIso haB hCount (fun p j => (hSides p j).trans hAB₀) hContact hRooms hRoom
  have hFamily : IsFamilyBoundary Finset.univ (fun p => (packet p).boundary a ha) capIn := by
    exact ⟨hCapAnchors, fun p _ => hCapTypes p⟩
  let L' := L.mono (hGC.trans hC)
  obtain ⟨_, gatherIn, _, hGatherIn, hG, hGpos, hGBound, _, hGather⟩ :=
    hMovie M hM a S B (B * (28 * (M : ℕ))) ha base L' (fun p => (packet p).boundary a ha) capIn
      hFamily hMatch ((hGC.trans hC).trans (hCmesh.trans hma))
      ((Nat.mul_le_mul_left 6 (hGC.trans hC)).trans (hg.trans hgS))
      (fun j => (Int.ofNat_le.mpr (hGC.trans hC)).trans (hBase j))
  let G := ∑ p, (L'.transfer p).duration
  let capStart := start + ((total - t : ℕ) : ℤ)
  let target := gatherIn.normalizeHeights M
  obtain ⟨A, hA, hACount, hASep⟩ := L.exists_sparseBoundary ha
  have hAnchor : gatherIn.anchors = A.anchors := (hGatherIn.agrees hA).1
  have hMargin (p : Site 2) (hp : p ∈ gatherIn.anchors) : BoundaryMargin a g base p := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (hGatherIn.anchors ▸ hp)
    exact hPark j p hj
  have hSparse : IsSparse M base S g target := Boundary_normalized_isSparse gatherIn hMargin
    (fun p hp q hq hn => hASep p (hAnchor ▸ hp) q (hAnchor ▸ hq) hn)
  obtain ⟨mid, hGatherStage, hMid⟩ := hGather (capStart - (G : ℤ))
  have hCard : Fintype.card (Option ↥T) = T.card + 1 := by simp
  rw [hCard] at hACount hGBound
  exact ⟨t, G, target, gatherIn, mid, capIn, ht, htMax, htTotal, htDiv, hG, hGpos, hGBound,
    by simpa only [target, Boundary.normalizeHeights, hAnchor] using hACount, hSparse,
    phase_symm (gatherIn.phaseMatched_normalizeHeights M), hMid, hGatherStage, hCapStage⟩

end ContinuousRectangleTilings


