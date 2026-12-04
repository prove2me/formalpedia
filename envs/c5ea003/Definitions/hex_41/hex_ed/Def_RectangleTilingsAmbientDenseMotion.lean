-- Prove2me | Definitions.hex_41.hex_ed.Def_RectangleTilingsAmbientDenseMotion
-- name    : RectangleTilingsAmbientDenseMotion
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:15:24.465945+00:00
-- url     : https://prove2.me/theorems/41ede257-5605-5efb-9d29-c3332e99c14b
-- title:
--   RectangleTilingsAmbientDenseMotion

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
import Definitions.hex_69.hex_3b.Def_RectangleTilingsNeutralParticleStages
import Definitions.hex_26.hex_2a.Def_RectangleTilingsDenseMotionStage
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_88.hex_2b.Def_RectangleTilingsSparseMotionStage
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6f.hex_17.Def_RectangleTilingsParticleMotion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-!
# Dense motion inside protected ambient stages

The local extraction box is one puncture of the ambient periodic
background. A residue-correct displacement leaves the moving particle
outside its old carrier and keeps the extension uniformly bounded.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle

open SparseDetourStages

/-- A dense extraction extension reaches the required isolation margin
using less than one extra period of longitudinal space. -/
theorem exists_denseExtraction_displacement (M grid gap : ℕ) (hM : 0 < M)
    {oldLower oldUpper carrierEnd : ℤ} (hord : oldLower ≤ oldUpper)
    (hcarrier : oldUpper ≤ carrierEnd) :
    ∃ D : ℕ, M ∣ D ∧
      carrierEnd + (gap : ℤ) ≤ oldLower + (D : ℤ) ∧
      (grid : ℤ) ≤ oldUpper + (D : ℤ) - carrierEnd ∧
      oldUpper + (D : ℤ) <
        carrierEnd + (max grid gap : ℕ) + (oldUpper - oldLower) + (M : ℤ) := by
  let target := carrierEnd - oldLower + (max grid gap : ℕ)
  obtain ⟨hd, hlo, hhi⟩ := roundUpMultiple_spec hM target
  have ht : 0 ≤ target := by
    dsimp [target]
    omega
  let D := (roundUpMultiple M target).toNat
  have hD : (D : ℤ) = roundUpMultiple M target := Int.toNat_of_nonneg (ht.trans hlo)
  have hgrid : (grid : ℤ) ≤ (max grid gap : ℕ) := Int.ofNat_le.mpr (le_max_left _ _)
  have hgap : (gap : ℤ) ≤ (max grid gap : ℕ) := Int.ofNat_le.mpr (le_max_right _ _)
  have hDlo : carrierEnd - oldLower + (max grid gap : ℕ) ≤ (D : ℤ) := by
    rw [hD]
    exact hlo
  have hDhi : (D : ℤ) < carrierEnd - oldLower + (max grid gap : ℕ) + (M : ℤ) := by
    rw [hD]
    exact hhi
  exact ⟨D, Int.natCast_dvd_natCast.mp (hD.symm ▸ hd), by omega, by omega, by omega⟩

/-- A positive local dense extraction or insertion extends to the whole
stage once its actual carrier and other stationary holes have the required
ambient spacing. -/
theorem exists_ambientDenseMotionStage_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (base B : HalfOpenLatticeBox 2) (T : Finset ι)
      (foreign : ι → HalfOpenLatticeBox 2) (grid : ℕ) (k : RegularBoxCellIndex B grid)
      (axis : Fin 2) (others : Finset (RegularBoxCellIndex B grid))
      (D low high : ℕ) (start : ℤ),
      let S := regularBoxCell B grid k
      let moved := S.translate (Pi.single axis (D : ℤ))
      let far := S.upper axis + (D : ℤ)
      let localCarrier := B.axisSlab axis (B.lower axis) far
      let inner := others.biUnion (fun l => (regularBoxCell B grid l).finsetCells)
      let outer := T.biUnion (fun t => (foreign t).finsetCells)
      let H := low + high
      StageGeometry C base T foreign localCarrier →
      C ≤ grid → (∀ i, (grid : ℤ) ≤ B.upper i - B.lower i) →
      (grid : ℤ) ≤ far - B.upper axis → M ∣ D →
      C ≤ low → C ≤ high → M ∣ H → k ∉ others →
      (∀ l ∈ others, (∀ i ≠ axis, l i = k i) → (l axis).val ≤ (k axis).val) →
      FiniteRegionTiling P (region base.finsetCells (outer ∪ inner) S.finsetCells moved.finsetCells
        start H low high) ∧
      FiniteRegionTiling P (region base.finsetCells (outer ∪ inner) moved.finsetCells S.finsetCells
        start H low high) := by
  obtain ⟨CB, hCB, hBack⟩ := hP.exists_periodicPuncturedBackground_three M (fun R hR => hM R hR 0)
  obtain ⟨CD, hCD, hDense⟩ := hP.exists_denseMotionStage_threshold M hM
  let C := max CB CD
  have hBC : CB ≤ C := le_max_left _ _
  have hDC : CD ≤ C := le_max_right _ _
  refine ⟨C, hCB.trans_le hBC, ?_⟩
  intro ι base B T foreign grid k axis others D low high start
  dsimp only
  intro hG hg hB hF hD hlo hhi hH hk hextreme
  let S := regularBoxCell B grid k
  let moved := S.translate (Pi.single axis (D : ℤ))
  let far := S.upper axis + (D : ℤ)
  let E := B.axisSlab axis (B.lower axis) far
  let inner := others.biUnion (fun l => (regularBoxCell B grid l).finsetCells)
  let outer := T.biUnion (fun t => (foreign t).finsetCells)
  let swept := S.axisSlab axis (S.lower axis) far
  let H := low + high
  have hg0 : 0 < grid := hCD.trans_le (hDC.trans hg)
  have hF' : (grid : ℤ) ≤ far - B.upper axis := hF
  have hFar : B.upper axis ≤ far := by omega
  have hThick (i : Fin 2) : (CB : ℤ) ≤ E.upper i - E.lower i := by
    have h0 := (Int.ofNat_le.mpr (hBC.trans hg)).trans (hB i)
    by_cases hi : i = axis
    · subst i
      change (CB : ℤ) ≤ (B.axisSlab axis (B.lower axis) far).upper axis -
        (B.axisSlab axis (B.lower axis) far).lower axis
      simp [HalfOpenLatticeBox.axisSlab]
      omega
    · simpa [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hi] using h0
  have hGB : StageGeometry CB base T foreign E := hG.mono hBC
  have hback := hBack base (holeTags T) (taggedHole E foreign) hGB.baseThick hGB.nested
    (fun o ho i => by
      cases o with
      | none => exact hThick i
      | some t => exact hGB.stationaryThick t (by simpa [holeTags] using ho) i)
    hGB.lowerGap hGB.upperGap hGB.separated start H hH
  rw [tagged_union] at hback
  have hEbase : E.finsetCells ⊆ base.finsetCells := by
    intro u hu
    apply (base.mem_finsetCells_iff u).mpr
    intro i
    have h := (hG.nested none (by simp [holeTags]) i)
    have hi := (E.mem_finsetCells_iff u).mp hu i
    exact ⟨h.1.trans hi.1, hi.2.trans_le h.2.2⟩
  have hDisj : Disjoint E.finsetCells outer := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hv
    have hs : E.SeparatedBy (foreign t) (6 * (C : ℤ)) :=
      hG.separated none (by simp [holeTags]) (some t) (by simpa [holeTags] using ht) (by simp)
    exact Finset.disjoint_left.mp (hs.disjoint_finsetCells (by positivity)) hu hut
  have hInner : inner ⊆ E.finsetCells := by
    intro u hu
    obtain ⟨l, _, hul⟩ := Finset.mem_biUnion.mp hu
    have hBmem := regularBoxCell_subset B grid hg0 hB l hul
    rw [B.mem_axisSlab_finsetCells]
    have hmem := (B.mem_finsetCells_iff u).mp hBmem
    exact ⟨(hmem axis).1, (hmem axis).2.trans_le hFar, fun j _ => hmem j⟩
  have hNest := regularBoxCell_nested B hg0 hB k
  have hSweep : swept.finsetCells ⊆ E.finsetCells := by
    intro u hu
    have hs := (S.mem_axisSlab_finsetCells axis (S.lower axis) far u).mp hu
    apply (B.mem_axisSlab_finsetCells axis (B.lower axis) far u).mpr
    exact ⟨(hNest axis).1.trans hs.1, hs.2.1,
      fun j hj => ⟨(hNest j).1.trans (hs.2.2 j hj).1, (hs.2.2 j hj).2.trans_le (hNest j).2.2⟩⟩
  obtain ⟨hS, hMoved, _, _⟩ := left_right_base_strips (B := S) axis D (hNest axis).2.1
  have hinner : tailPrismCells start H inner ⊆ tailPrismCells start H E.finsetCells := by
    intro u hu
    obtain ⟨hl, hh, ht⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh, hInner ht⟩
  have hstage := hDense B grid k axis others D low high start (hDC.trans hg) hB hF' hD
    (hDC.trans hlo) (hDC.trans hhi) hH hk hextreme
  have htime : start + (H : ℤ) - (high : ℤ) = start + (low : ℤ) := by
    simp only [H, Nat.cast_add]
    ring
  have hUnion : tailPrismCells start H (outer ∪ inner) =
      tailPrismCells start H outer ∪ tailPrismCells start H inner := by
    ext u
    simp only [mem_tailPrismCells, Finset.mem_union]
    tauto
  have hglue (F G : Finset (Site 2))
      (hF : F ⊆ E.finsetCells) (hG : G ⊆ E.finsetCells)
      (htile : FiniteRegionTiling P (tailPrismCells start H E.finsetCells \
        (tailPrismCells start H inner ∪
          (tailPrismCells start low F ∪ tailPrismCells (start + (low : ℤ)) high G)))) :
      FiniteRegionTiling P (region base.finsetCells (outer ∪ inner) F G start H low high) := by
    rw [region, htime, hUnion, Finset.union_assoc]
    exact assemble_particle_sweep _ _ _ _ _ _ hEbase hDisj hback htile
      (Finset.union_subset hinner (tailPrismCells_two_reserves hF hG _ _ _))
  exact ⟨hglue _ _ (hS.trans hSweep) (hMoved.trans hSweep) hstage.1,
    hglue _ _ (hMoved.trans hSweep) (hS.trans hSweep) hstage.2⟩

end ContinuousRectangleTilings.TypedParticle


