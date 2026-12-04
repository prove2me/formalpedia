-- Prove2me | Definitions.hex_0a.hex_d9.Def_RectangleTilingsStoredPortBlocks
-- name    : RectangleTilingsStoredPortBlocks
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:44:51.81576+00:00
-- url     : https://prove2.me/theorems/0ad9df6c-b8e9-5a9c-bdac-0c940b0b803d
-- title:
--   RectangleTilingsStoredPortBlocks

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
import Definitions.hex_aa.hex_6b.Def_RectangleTilingsSparseParkedBoundaries
import Definitions.hex_9a.hex_c7.Def_RectangleTilingsFarPortTransport
import Definitions.hex_26.hex_e2.Def_RectangleTilingsContactFamilyPassive
import Definitions.hex_c4.hex_24.Def_RectangleTilingsSparseRelationRealization
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_45.Def_RectangleTilingsSparseContextTransport
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedRelationLayout
import Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
import Definitions.hex_26.hex_1a.Def_RectangleTilingsPortParkingMovie
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_9c.hex_93.Def_RectangleTilingsContactFamilyMovies
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Complete one physical absorption, dispersal, and far-storage block. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours SparseContextTransport ParticleParking
open MultiDenseTransferChain SparseRelationRealization RealizedParticleReplacement

/-- New dense carriers disperse before moving to distant parking.
Earlier parked particles retain their original positions. The result
is a complete physical block with the exact holes and a uniform time bound. -/
theorem exists_storePhysicalPortBlock_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ {ι κ : Type} [Fintype ι] [Nonempty ι] (a C S B D g Q N F W farGap : ℕ) (ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (L : ContactFamilyLayout ι P M a C S B D base)
        (packet : ι → Boundary a) (old active : Boundary a)
        (hCross : Disjoint old.footprints active.footprints)
        (forbidden : Finset κ) (O : κ → HalfOpenLatticeBox 2)
        (start : ℤ) (H : ℕ) (holes : Finset (Site 3)),
      C₀ ≤ C → C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S → S ≤ farGap → a ≤ W →
      isolation (Q + N) (M : ℕ) a a g ≤ (S : ℤ) →
      1 ≤ B → 2 * (M : ℕ) ≤ D → Fintype.card ι * B ≤ N → old.anchors.card ≤ Q →
      (∀ j, (C : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j u, u ∈ (L.transfer j).sparse.anchors → BoundaryMargin a g base u) →
      (∀ j u, u ∈ old.anchors → (L.work j).SeparatedBy (square a u) (S : ℤ)) →
      IsSparse M base S g old →
      forbidden.card ≤ F → (∀ t ∈ forbidden, ∀ j, (O t).upper j - (O t).lower j ≤ (W : ℤ)) →
      (∀ u ∈ old.anchors, ∀ t ∈ forbidden, (square a u).SeparatedBy (O t) (farGap : ℤ)) →
      (∀ j, (ParticleParking.threshold (F + Q) N W (M : ℕ) farGap : ℤ) ≤ base.upper j - base.lower j) →
      (∀ j, (transportWidth Q N a (M : ℕ) S g : ℤ) ≤ base.upper j - base.lower j) →
      IsFamilyBoundary Finset.univ packet active →
      (∀ j, PhaseMatched (M : ℕ) (packet j) (L.transfer j).dense ∧ 0 < (packet j).anchors.card) →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] → (M : ℕ) ∣ H →
      PositiveBoundaryStage P base.finsetCells old (old.append active hCross) holes start H →
      ∃ (block : ProtectedPortBlock P M base a) (parked : Boundary a),
        block.input = old ∧ block.start = start ∧ block.absorptionHeight = H ∧ block.holes = holes ∧
        block.dispersalHeight ≤ (Fintype.card ι + Q) * D + 40 * N * (M : ℕ) ∧
        PhaseMatched (M : ℕ) block.parked parked ∧ IsSparse M base S g parked ∧
        parked.anchors.card ≤ old.anchors.card + N ∧
        (∀ x ∈ parked.anchors, ∀ t ∈ forbidden, (square a x).SeparatedBy (O t) (farGap : ℤ)) := by
  classical
  obtain ⟨Cf, hCf, hFar⟩ := exists_farPortTransport_uniform_threshold hP
  obtain ⟨Cm, _, hMovie⟩ := exists_contactFamily_movies_matched_uniform_threshold hP
  obtain ⟨Cj, hJoin⟩ := exists_protectedPortBlock_appendParking_uniform_threshold hP
  let C₀ := max Cf (max Cm Cj)
  have hf₀ : Cf ≤ C₀ := le_max_left _ _
  have hm₀ : Cm ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hj₀ : Cj ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₀, hCf.trans_le hf₀, ?_⟩
  intro M hM ι κ inst inst₀ a C S B D g Q N F W farGap ha base L packet old active hCross
    forbidden O start H holes hC₀ hCM hCa hg hgS hSfar haW hIso hB hD hNB hQ hBase hPark hClear
    hOld hF hO hOldAway hRoom hWide hActive hPacket hStart hH hAbs
  have hOldContact (u : Site 2) (hu : u ∈ old.anchors) : AmbientContact C base (square a u) := by
    have hc : (C : ℤ) ≤ g := Int.ofNat_le.mpr (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have h := hOld.margin u hu j
      change base.lower j ≤ u j ∧ u j ≤ u j + (a : ℤ) ∧ u j + (a : ℤ) ≤ base.upper j
      omega
    · intro j
      have h := (hOld.margin u hu j).1
      exact Or.inr (by change (C : ℤ) ≤ u j - base.lower j; omega)
    · intro j
      have h := (hOld.margin u hu j).2
      exact Or.inr (by change (C : ℤ) ≤ base.upper j - (u j + (a : ℤ)); omega)
  let all := L.withPassive old ha (fun u hu => (hOld.height u hu).2.le) hOldContact hOld.separated hClear hB hD
  let setup := all.mono (hm₀.trans hC₀)
  let physical := Sum.elim packet (fun u : ↥old.anchors => Boundary.single a u.val (old.height u.val))
  have hFamily := isFamilyBoundary_append_passive_univ ha packet old active hActive hCross
  have hPhaseLocal (j : ι ⊕ ↥old.anchors) :
      PhaseMatched (M : ℕ) (physical j) (setup.transfer j).dense := by
    cases j with
    | inl j => exact (hPacket j).1
    | inr j => exact ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩
  obtain ⟨dense, sparse, hDense, hSparse, hHD, hPos, hBudget, hDisperse, _⟩ :=
    hMovie M hM a S B D ha base setup physical (old.append active hCross)
      hFamily hPhaseLocal ((hm₀.trans hC₀).trans hCa)
      ((Nat.mul_le_mul_left 6 (hm₀.trans hC₀)).trans (hg.trans hgS))
      (fun j => (Int.ofNat_le.mpr (hm₀.trans hC₀)).trans (hBase j))
  obtain ⟨A, hA, hCountA, hSepA⟩ := L.exists_sparseBoundary ha
  let new := A.normalizeHeights M
  have hAt (u : Site 2) (hu : u ∈ new.anchors) :
      ∃ j : ι, u ∈ (L.transfer j).sparse.anchors := by
    change u ∈ A.anchors at hu
    obtain ⟨j, _, hu⟩ := Finset.mem_biUnion.mp (hA.anchors ▸ hu)
    exact ⟨j, hu⟩
  have hNewContact (u : Site 2) (hu : u ∈ new.anchors) : BoundaryMargin a g base u := by
    obtain ⟨j, hm⟩ := hAt u hu
    exact hPark j u hm
  have hNewClear (u : Site 2) (hu : u ∈ new.anchors) (v : Site 2) (hv : v ∈ old.anchors) :
      (square a u).SeparatedBy (square a v) (S : ℤ) := by
    obtain ⟨j, hu⟩ := hAt u hu
    exact (hClear j v hv).subbox_left (L.parkedNested j u hu)
  have hNew : 0 < new.anchors.card := by
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    have hi := congrArg Multiset.card (L.transfer j).inventory
    rw [ProtectedRelationLayout.inventory_card, ProtectedRelationLayout.inventory_card, ← (hPacket j).1.1] at hi
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hi ▸ (hPacket j).2)
    exact Finset.card_pos.mpr ⟨u, hA.anchors.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩⟩
  obtain ⟨far, hFarCount, _, hFarType, hFarMargin, hFarAway, hFarSep, hFarOld,
      hOldNew, hOldFar, hTimePeriod, hTimeBound, hTransport⟩ :=
    hFar M hM a g S Q N F W farGap ha base old new forbidden O
      ((hf₀.trans hC₀).trans hCM) ((hf₀.trans hC₀).trans hCa)
      ((Nat.mul_le_mul_left 6 (hf₀.trans hC₀)).trans hg) hgS hSfar haW hIso
      hQ (hCountA.trans hNB) hNew hF hO
      (fun u hu => (hOld.height u hu).2.le.trans (by omega))
      (fun u _ => phaseHeight_bounds M (A.height u))
      hOld.margin hNewContact hOld.separated hSepA hNewClear hRoom hWide
  let stored := old.append far hOldFar
  have hSS' : (S : ℤ) ≤ farGap := Int.ofNat_le.mpr hSfar
  have hFarLayout : IsSparse M base S g far := by
    refine ⟨hFarType, ?_, fun u hu v hv hn => (hFarSep u hu v hv hn).lower_gap hSS'⟩
    intro u hu j
    have hh := hFarMargin u hu j
    have hg' : (g : ℤ) ≤ farGap := Int.ofNat_le.mpr (hgS.trans hSfar)
    exact ⟨by omega, by omega⟩
  have hStored := hOld.append_with_count hFarLayout ha hOldFar
    (fun u hu v hv => (hFarOld u hu v hv).lower_gap hSS')
  have hSparseEq : (fun j => (setup.transfer j).sparse) =
      Sum.elim (fun j => (L.transfer j).sparse) (fun x : ↥old.anchors => Boundary.single a x.val (old.height x.val)) := by
    funext j
    cases j <;> rfl
  rw [hSparseEq] at hSparse
  have hAP : (old.append A hOldNew).Agrees sparse :=
    (isFamilyBoundary_append_passive_univ ha (fun j => (L.transfer j).sparse) old A hA hOldNew).agrees hSparse
  obtain ⟨out, hOut, hpOut⟩ := hDisperse (start + (H : ℤ))
  let K := ∑ j, (setup.transfer j).duration
  let block : ProtectedPortBlock P M base a :=
    ⟨start, H, K, old, old.append active hCross, dense, out, holes, hStart, hH, hHD, hAbs, hOut, hDense⟩
  have hp₁ : PhaseMatched (M : ℕ) out (old.append A hOldNew) := hpOut.trans (phase_symm (hAP.phaseMatched _))
  have hp₂ := phase_append_right old (A.phaseMatched_normalizeHeights M) hOldNew hOldNew
  obtain ⟨final, hFinal, hFinMatch⟩ := hTransport block.finish
  obtain ⟨combined, hStart', hH', hTime', hOld', hHoles', _, hMatch⟩ :=
    hJoin M hM block (old.append new hOldNew) final stored _ ((hj₀.trans hC₀).trans hCa)
      hTimePeriod (hp₁.trans hp₂) hFinal hFinMatch
  have hK : K ≤ (Fintype.card ι + Q) * D := by
    rw [Fintype.card_sum, Fintype.card_coe] at hBudget
    exact hBudget.trans (Nat.mul_le_mul_right D (Nat.add_le_add_left hQ _))
  refine ⟨combined, stored, hOld', hStart', hH', hHoles', ?_, hMatch, hStored.1, ?_, ?_⟩
  · rw [hTime']
    exact Nat.add_le_add hK hTimeBound
  · rw [hStored.2]
    exact Nat.add_le_add_left (hFarCount.trans_le (hCountA.trans hNB)) _
  · intro u hu t ht
    exact (Finset.mem_union.mp hu).elim (fun h => hOldAway u h t ht) (fun h => hFarAway u h t ht)

end ContinuousRectangleTilings


