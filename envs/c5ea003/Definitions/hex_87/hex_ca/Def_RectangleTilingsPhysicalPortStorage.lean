-- Prove2me | Definitions.hex_87.hex_ca.Def_RectangleTilingsPhysicalPortStorage
-- name    : RectangleTilingsPhysicalPortStorage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:47:02.276365+00:00
-- url     : https://prove2.me/theorems/87ca3f85-61bf-5aa0-bebd-cb8476f8b03f
-- title:
--   RectangleTilingsPhysicalPortStorage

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
import Definitions.hex_ba.hex_b8.Def_RectangleTilingsPhysicalPortPackets
import Definitions.hex_0a.hex_d9.Def_RectangleTilingsStoredPortBlocks
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_b1.hex_b4.Def_RectangleTilingsOrientedCarrierTransfer
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_9c.hex_93.Def_RectangleTilingsContactFamilyMovies
import Definitions.hex_eb.hex_73.Def_RectangleTilingsConstructedContactFamily
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Allocate all post-absorption work from actual physical carrier boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours SparseContextTransport ParticleParking
open OrientedCarrierTransfer ConstructedContactFamily MultiDenseTransferChain SparseRelationRealization

/-- From the literal emitted macro packets and their clearance, build
all local work, disperse the packets, and store them out of the way of
the complete future schedule. -/
theorem exists_storeConstructedPhysicalPortBlock_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ {ι κ : Type} [Fintype ι] [Nonempty ι]
        (a C S B B₀ g Q N F W farGap : ℕ) (ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (sizes : ι → Box 2) (packet : ∀ j, Packet (sizes j))
        (old active : Boundary a) (hCross : Disjoint old.footprints active.footprints)
        (forbidden : Finset κ) (O : κ → HalfOpenLatticeBox 2)
        (start : ℤ) (H : ℕ) (holes : Finset (Site 3)),
      let extent := workBudget B a (M : ℕ) g S B₀
      C₀ ≤ C → C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S → S ≤ farGap → a ≤ W → a ≤ B₀ →
      isolation (Q + N) (M : ℕ) a a g ≤ (S : ℤ) → isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) →
      Fintype.card ι * B ≤ N → old.anchors.card ≤ Q →
      (∀ j, ((2 * extent : ℕ) : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (C : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, 0 < (packet j).occupied.card ∧ (packet j).occupied.card ≤ B) →
      (∀ j k, a * (sizes j k : ℕ) ≤ B₀) →
      (∀ j, AmbientContact C base ((packet j).carrier a)) →
      (∀ i j, i ≠ j → ((packet i).carrier a).SeparatedBy ((packet j).carrier a)
        (((S + 2 * (extent + C) : ℕ) : ℤ))) →
      (∀ j u, u ∈ old.anchors → ((packet j).carrier a).SeparatedBy (square a u)
        (((S + extent + C : ℕ) : ℤ))) →
      IsSparse M base S g old →
      forbidden.card ≤ F → (∀ t ∈ forbidden, ∀ j, (O t).upper j - (O t).lower j ≤ (W : ℤ)) →
      (∀ u ∈ old.anchors, ∀ t ∈ forbidden, (square a u).SeparatedBy (O t) (farGap : ℤ)) →
      (∀ j, (ParticleParking.threshold (F + Q) N W (M : ℕ) farGap : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (transportWidth Q N a (M : ℕ) S g : ℤ) ≤ base.upper j - base.lower j) →
      IsFamilyBoundary Finset.univ (fun j => (packet j).boundary a ha) active →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] → (M : ℕ) ∣ H →
      PositiveBoundaryStage P base.finsetCells old (old.append active hCross) holes start H →
      ∃ (block : ProtectedPortBlock P M base a) (parked : Boundary a),
        block.input = old ∧ block.start = start ∧ block.absorptionHeight = H ∧ block.holes = holes ∧
        block.dispersalHeight ≤ (Fintype.card ι + Q) * (B * (28 * (M : ℕ))) + 40 * N * (M : ℕ) ∧
        PhaseMatched (M : ℕ) block.parked parked ∧ IsSparse M base S g parked ∧
        parked.anchors.card ≤ old.anchors.card + N ∧
        (∀ x ∈ parked.anchors, ∀ t ∈ forbidden, (square a x).SeparatedBy (O t) (farGap : ℤ)) := by
  obtain ⟨Cl, hCl, hLayout⟩ := exists_contactFamilyLayout_uniform_threshold hP
  obtain ⟨Cb, _, hBlock⟩ := exists_storePhysicalPortBlock_uniform_threshold hP
  let C₀ := max Cl Cb
  have hLC : Cl ≤ C₀ := le_max_left _ _
  have hBC : Cb ≤ C₀ := le_max_right _ _
  refine ⟨C₀, hCl.trans_le hLC, ?_⟩
  intro M hM ι κ inst inst₀ a C S B B₀ g Q N F W farGap ha base sizes packet old active hCross forbidden O start H holes
  dsimp only
  intro hC hCM hCa hg hgS hSfar hAW hAB hIso hIsoLocal hN hQ hRoomLocal hBase hCount hWidth hContact hSep
    hOldClear hOld hF hO hOldAway hRoom hWide hActive hStart hH hAbs
  let extent := workBudget B a (M : ℕ) g S B₀
  obtain ⟨L, hPhase, hWork, _, hPark, hNest⟩ :=
    hLayout M hM sizes packet base a C g S B B₀ ha (hLC.trans hC) hCM hCa hg hgS
      hIsoLocal hAB hCount hWidth hContact hSep hRoomLocal
  have hClear (j : ι) (u : Site 2) (hu : u ∈ old.anchors) : (L.work j).SeparatedBy (square a u) (S : ℤ) := by
    obtain ⟨k, hs | hs⟩ := hOldClear j u hu
    all_goals
      have hWidth := (hWork j k).2
      have hCut := hNest j k
      push_cast at hs hWidth
    · exact ⟨k, Or.inl (by omega)⟩
    · exact ⟨k, Or.inr (by omega)⟩
  have hB : 1 ≤ B := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    exact ((hCount j).1).trans_le (hCount j).2
  have hD : 2 * (M : ℕ) ≤ B * (28 * (M : ℕ)) := by
    calc
      2 * (M : ℕ) ≤ 28 * (M : ℕ) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ B * (28 * (M : ℕ)) := by simpa using Nat.mul_le_mul_right (28 * (M : ℕ)) hB
  have hActiveCount (j : ι) : 0 < ((packet j).boundary a ha).anchors.card := by
    change 0 < ((packet j).occupied.map (macroAnchorEmbedding (packet j).origin a ha (sizes j))).card
    rw [Finset.card_map]
    exact (hCount j).1
  exact hBlock M hM a C S B (B * (28 * (M : ℕ))) g Q N F W farGap ha base L
    (fun j => (packet j).boundary a ha) old active hCross forbidden O start H holes
    (hBC.trans hC) hCM hCa hg hgS hSfar hAW hIso hB hD hN hQ hBase hPark hClear hOld
    hF hO hOldAway hRoom hWide hActive (fun j => ⟨hPhase j, hActiveCount j⟩) hStart hH hAbs

end ContinuousRectangleTilings


