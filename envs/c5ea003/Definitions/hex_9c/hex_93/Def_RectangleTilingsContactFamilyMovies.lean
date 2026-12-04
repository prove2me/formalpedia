-- Prove2me | Definitions.hex_9c.hex_93.Def_RectangleTilingsContactFamilyMovies
-- name    : RectangleTilingsContactFamilyMovies
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:42:29.010914+00:00
-- url     : https://prove2.me/theorems/9c93088a-1ee0-5a93-93d8-3d3c680bd328
-- title:
--   RectangleTilingsContactFamilyMovies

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
import Definitions.hex_e0.hex_a9.Def_RectangleTilingsBoundaryHeightNormalization
import Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_2f.hex_f6.Def_RectangleTilingsMultiDenseCarrierGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Gather and disperse the same actual family at arbitrary absolute cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings.MultiDenseTransferChain

open TypedParticle ParticleBoundaryStages SparseDetours RealizedParticleReplacement

/-- Local rectangles and transfers for a protected finite family. -/
structure ContactFamilyLayout (ι : Type) (P : Finset (Box 3)) (M : ℕ+) (a C S B D : ℕ)
    (base : HalfOpenLatticeBox 2) where
  work : ι → HalfOpenLatticeBox 2
  transfer : ∀ j, BoundaryTransfer P M (a := a) (work j).finsetCells
  origin : ι → Site 2
  sizes : ι → Box 2
  occupied : ∀ j, Finset (Offset (sizes j))
  workContact : ∀ j, AmbientContact C base (work j)
  denseContact : ∀ j, AmbientContact C base (macroGridBox (origin j) a (sizes j))
  parkedContact : ∀ j u, u ∈ (transfer j).sparse.anchors → AmbientContact C base (square a u)
  workSeparated : ∀ i j, i ≠ j → (work i).SeparatedBy (work j) (S : ℤ)
  denseNested : ∀ j, (macroGridBox (origin j) a (sizes j)).IsNestedIn (work j)
  parkedNested : ∀ j u, u ∈ (transfer j).sparse.anchors → (square a u).IsNestedIn (work j)
  parkedSeparated : ∀ j u, u ∈ (transfer j).sparse.anchors → ∀ v ∈ (transfer j).sparse.anchors,
    u ≠ v → (square a u).SeparatedBy (square a v) (S : ℤ)
  denseFootprints : ∀ j, (transfer j).dense.footprints =
    (occupied j).biUnion (fun o => (macroCellBox (origin j) a o).finsetCells)
  parkedCount : ∀ j, (transfer j).sparse.anchors.card ≤ B
  heightBound : ∀ j u, (u ∈ (transfer j).dense.anchors → (transfer j).dense.height u ≤ 2 * (M : ℕ)) ∧
    (u ∈ (transfer j).sparse.anchors → (transfer j).sparse.height u ≤ 2 * (M : ℕ))
  duration : ∀ j, 2 * (M : ℕ) ≤ (transfer j).duration ∧ (transfer j).duration ≤ D

def ContactFamilyLayout.mono {ι : Type} {P : Finset (Box 3)} {M : ℕ+}
    {a C c S B D : ℕ} {base : HalfOpenLatticeBox 2}
    (L : ContactFamilyLayout ι P M a C S B D base) (h : c ≤ C) :
    ContactFamilyLayout ι P M a c S B D base := by
  have hc : (c : ℤ) ≤ C := Int.ofNat_le.mpr h
  let weaken (X : HalfOpenLatticeBox 2) (hX : AmbientContact C base X) : AmbientContact c base X :=
    ⟨hX.nested, fun j => (hX.lowerGap j).imp id (hc.trans),
      fun j => (hX.upperGap j).imp id (hc.trans)⟩
  exact { L with
    workContact := fun j => weaken _ (L.workContact j)
    denseContact := fun j => weaken _ (L.denseContact j)
    parkedContact := fun j u hu => weaken _ (L.parkedContact j u hu) }

private theorem isFamilyBoundary_univ_reindex {ι κ : Type} [Fintype ι] [Fintype κ] {a : ℕ}
    (e : κ ≃ ι) (packet : ι → Boundary a) {S : Boundary a}
    (h : IsFamilyBoundary Finset.univ (packet ∘ e) S) :
    IsFamilyBoundary Finset.univ packet S := by
  classical
  refine ⟨?_, ?_⟩
  · rw [h.anchors]
    ext u
    constructor
    · intro hu
      obtain ⟨k, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨e k, Finset.mem_univ _, hu⟩
    · intro hu
      obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨e.symm i, Finset.mem_univ _, by simpa using hu⟩
  · intro i _ u hu
    simpa using h.height (e.symm i) (Finset.mem_univ _) u (by simpa using hu)

/-- An attachment index retains every actual packet and every anchor
height. It can be passed directly to finite carrier movies. -/
theorem isFamilyBoundary_attach_iff {ι : Type*} {a : ℕ} (I : Finset ι)
    (packet : ι → Boundary a) (S : Boundary a) :
    IsFamilyBoundary (Finset.univ : Finset ↥I) (fun p => packet p.val) S ↔
      IsFamilyBoundary I packet S := by
  classical
  have hAnchor : (Finset.univ : Finset ↥I).biUnion (fun p => (packet p.val).anchors) =
      I.biUnion (fun p => (packet p).anchors) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨p.val, p.property, hu⟩
    · intro hx
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, hu⟩
  exact ⟨fun h => ⟨h.anchors.trans hAnchor, fun p hp x hx => h.height ⟨p, hp⟩ (Finset.mem_univ _) x hx⟩,
    fun h => ⟨h.anchors.trans hAnchor.symm, fun p _ x hx => h.height p.val p.property x hx⟩⟩

theorem IsFamilyBoundary.congr_packets {ι : Type*} {a : ℕ} {I : Finset ι}
    {F G : ι → Boundary a} {S : Boundary a}
    (h : IsFamilyBoundary I F S) (hEq : ∀ j ∈ I, (F j).Agrees (G j)) :
    IsFamilyBoundary I G S := by
  classical
  refine ⟨h.anchors.trans (Finset.biUnion_congr rfl (fun j hj => (hEq j hj).1)), ?_⟩
  intro j hj u hu
  have ht : u ∈ (F j).anchors := (hEq j hj).1.symm ▸ hu
  exact (h.height j hj u ht).trans ((hEq j hj).2 u ht)

/-- Reindex the actual packets and use a single pair of canonical
boundaries for the full gather and dispersal. -/
theorem exists_contactFamily_movies_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (a S B D : ℕ) (_ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (L : ContactFamilyLayout ι P M a C S B D base),
      C ≤ a → 6 * C ≤ S → (∀ k, (C : ℤ) ≤ base.upper k - base.lower k) →
      ∃ dense sparse : Boundary a,
        IsFamilyBoundary Finset.univ (fun j => (L.transfer j).dense) dense ∧
        IsFamilyBoundary Finset.univ (fun j => (L.transfer j).sparse) sparse ∧
        let H := ∑ j, (L.transfer j).duration
        (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ Fintype.card ι * D ∧
        (∀ start : ℤ, ∃ out : Boundary a,
          PositiveBoundaryStage P base.finsetCells dense out ∅ start H ∧ PhaseMatched (M : ℕ) out sparse) ∧
        (∀ start : ℤ, ∃ out : Boundary a,
          PositiveBoundaryStage P base.finsetCells sparse out ∅ start H ∧ PhaseMatched (M : ℕ) out dense) := by
  classical
  obtain ⟨Cd, hCd, hD⟩ := exists_multi_disperse_contacts_uniform_threshold hP
  obtain ⟨Cg, _, hG⟩ := exists_multi_gather_contacts_uniform_threshold hP
  let C := max Cd Cg
  have hdC : Cd ≤ C := le_max_left _ _
  have hgC : Cg ≤ C := le_max_right _ _
  refine ⟨C, hCd.trans_le hdC, ?_⟩
  intro M hM ι inst inst₀ a S B D ha base L hCa hCS hBase
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let W (j : Fin (Fintype.card ι)) := L.work (e j)
  let T (j : Fin (Fintype.card ι)) := L.transfer (e j)
  let origin (j : Fin (Fintype.card ι)) := L.origin (e j)
  let sizes (j : Fin (Fintype.card ι)) := L.sizes (e j)
  have hMono (c : ℕ) (hc : c ≤ C) {Q : HalfOpenLatticeBox 2} (h : AmbientContact C base Q) :
      AmbientContact c base Q :=
    ⟨h.nested, fun j => (h.lowerGap j).imp id ((Int.ofNat_le.mpr hc).trans),
      fun j => (h.upperGap j).imp id ((Int.ofNat_le.mpr hc).trans)⟩
  have hCS' (c : ℕ) (hc : c ≤ C) : 6 * c ≤ S := (Nat.mul_le_mul_left 6 hc).trans hCS
  have hBase' (c : ℕ) (hc : c ≤ C) (k : Fin 2) : (c : ℤ) ≤ base.upper k - base.lower k :=
    (Int.ofNat_le.mpr hc).trans (hBase k)
  have hSize : 0 < Fintype.card ι := Fintype.card_pos
  have hWork (i j : Fin (Fintype.card ι)) (hne : i ≠ j) : (W i).SeparatedBy (W j) (S : ℤ) :=
    L.workSeparated (e i) (e j) (fun he => hne (e.injective he))
  have hTime (j : Fin (Fintype.card ι)) : 0 < (T j).duration ∧ (T j).duration ≤ D :=
    ⟨(Nat.mul_pos (by decide) M.pos).trans_le (L.duration (e j)).1, (L.duration (e j)).2⟩
  obtain ⟨_, dense, sparse, hDense, hSparse, hDisperse⟩ :=
    hD M hM a ha base W T origin sizes (fun j => L.occupied (e j)) S B (2 * (M : ℕ)) D
      hSize (hdC.trans hCa) (hCS' Cd hdC) (hBase' Cd hdC)
      (fun j => hMono Cd hdC (L.workContact (e j))) (fun j => hMono Cd hdC (L.denseContact (e j)))
      (fun j u hu => hMono Cd hdC (L.parkedContact (e j) u hu)) hWork
      (fun j => L.denseNested (e j)) (fun j => L.parkedNested (e j)) (fun j => L.parkedSeparated (e j))
      (fun j => L.denseFootprints (e j)) (fun j => L.parkedCount (e j))
      (fun j => L.heightBound (e j)) (fun j => (L.duration (e j)).1) hTime
  obtain ⟨_, sparse', dense', hSparse', hDense', hGather⟩ :=
    hG M hM a ha base W T origin sizes (fun j => L.occupied (e j)) S B (2 * (M : ℕ)) D
      hSize (hgC.trans hCa) (hCS' Cg hgC) (hBase' Cg hgC)
      (fun j => hMono Cg hgC (L.workContact (e j))) (fun j => hMono Cg hgC (L.denseContact (e j)))
      (fun j u hu => hMono Cg hgC (L.parkedContact (e j) u hu)) hWork
      (fun j => L.denseNested (e j)) (fun j => L.parkedNested (e j)) (fun j => L.parkedSeparated (e j))
      (fun j => L.denseFootprints (e j)) (fun j => L.parkedCount (e j))
      (fun j => L.heightBound (e j)) (fun j => (L.duration (e j)).1) hTime
  have hSum : (∑ j : Fin (Fintype.card ι), (T j).duration) = ∑ j, (L.transfer j).duration :=
    e.sum_comp (fun j => (L.transfer j).duration)
  obtain ⟨_, _, _, hDiv, hPos, hMax⟩ := hDisperse 0
  rw [hSum] at hDiv hPos hMax
  refine ⟨dense, sparse,
    isFamilyBoundary_univ_reindex e (fun j => (L.transfer j).dense) hDense,
    isFamilyBoundary_univ_reindex e (fun j => (L.transfer j).sparse) hSparse,
    hDiv, hPos, hMax, ?_, ?_⟩
  · intro start
    obtain ⟨out, hStage, hPhase, _, _, _⟩ := hDisperse start
    exact ⟨out, hSum ▸ hStage, hPhase⟩
  · intro start
    obtain ⟨out, hStage, hPhase, _, _, _⟩ := hGather start
    have hs := hSparse'.agrees hSparse
    have hd : PhaseMatched (M : ℕ) dense' dense :=
      familyBoundary_phaseMatched Finset.univ hDense' hDense (fun _ _ => ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩)
    exact ⟨out, hSum ▸ (ParticleTransportStages.PositiveBoundaryStage.of_agrees hStage hs
      ⟨rfl, fun _ _ => rfl⟩), hPhase.trans hd⟩

/-- Compose the local phase matches with the exact physical family.
The dense cut may retain its original height types. -/
theorem exists_contactFamily_movies_matched_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (a S B D : ℕ) (_ha : 0 < a)
        (base : HalfOpenLatticeBox 2) (L : ContactFamilyLayout ι P M a C S B D base)
        (packet : ι → Boundary a) (physical : Boundary a),
      IsFamilyBoundary Finset.univ packet physical →
      (∀ j, PhaseMatched (M : ℕ) (packet j) (L.transfer j).dense) →
      C ≤ a → 6 * C ≤ S → (∀ k, (C : ℤ) ≤ base.upper k - base.lower k) →
      ∃ dense sparse : Boundary a,
        PhaseMatched (M : ℕ) physical dense ∧
        IsFamilyBoundary Finset.univ (fun j => (L.transfer j).sparse) sparse ∧
        let H := ∑ j, (L.transfer j).duration
        (M : ℕ) ∣ H ∧ 0 < H ∧ H ≤ Fintype.card ι * D ∧
        (∀ start : ℤ, ∃ out : Boundary a,
          PositiveBoundaryStage P base.finsetCells dense out ∅ start H ∧ PhaseMatched (M : ℕ) out sparse) ∧
        (∀ start : ℤ, ∃ out : Boundary a,
          PositiveBoundaryStage P base.finsetCells sparse out ∅ start H ∧ PhaseMatched (M : ℕ) out physical) := by
  obtain ⟨C, hC, hMovie⟩ := exists_contactFamily_movies_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM ι inst inst₀ a S B D ha base L packet physical hPhysical hPacket hSide hS hBase
  obtain ⟨dense, sparse, hDense, hSparse, hH, hPos, hBound, hDisperse, hGather⟩ :=
    hMovie M hM a S B D ha base L hSide hS hBase
  have hPhase := familyBoundary_phaseMatched Finset.univ hPhysical hDense (fun j _ => hPacket j)
  refine ⟨dense, sparse, hPhase, hSparse, hH, hPos, hBound, hDisperse, ?_⟩
  intro start
  obtain ⟨out, hStage, hm⟩ := hGather start
  exact ⟨out, hStage, hm.trans ⟨hPhase.1.symm, fun x hx => (hPhase.2 x (hPhase.1.symm ▸ hx)).symm⟩⟩

end ContinuousRectangleTilings.MultiDenseTransferChain


