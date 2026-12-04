-- Prove2me | Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
-- name    : RectangleTilingsBoundedPhysicalHoleFiller
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:50:24.540796+00:00
-- url     : https://prove2.me/theorems/ef13ff83-3f7b-5b44-bd8b-56c388d7d68a
-- title:
--   RectangleTilingsBoundedPhysicalHoleFiller

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_6a.hex_16.Def_RectangleTilingsBoundedHoleSchedule
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Enlarge each bounded physical hole by periodic collars, then fill the
remaining macro-hole region without changing any original removed cells. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle BoundedHoleSchedule

private theorem tile_periodicCollar {P : Finset (Box 3)} (M cutoff : ℕ)
    (fill : ∀ B : HalfOpenLatticeBox 3, (∀ i, (cutoff : ℤ) ≤ B.upper i - B.lower i) →
      (∃ i, (M : ℤ) ∣ B.upper i - B.lower i) → FiniteRegionTiling P B.finsetCells)
    (outer inner : HalfOpenLatticeBox 3) (hnested : inner.IsNestedIn outer)
    (hWidth : ∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j)
    (hLo : ∀ j, let k := inner.lower j - outer.lower j
      k = 0 ∨ (cutoff : ℤ) ≤ k ∧ (M : ℤ) ∣ k)
    (hHi : ∀ j, let k := outer.upper j - inner.upper j
      k = 0 ∨ (cutoff : ℤ) ≤ k ∧ (M : ℤ) ∣ k) :
    FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  apply finiteRegionTiling_shell_of_slabs hnested
  intro i b
  let S := shellSlab outer inner i b
  have hSpan : S.upper i - S.lower i = 0 ∨
      (cutoff : ℤ) ≤ S.upper i - S.lower i ∧ (M : ℤ) ∣ S.upper i - S.lower i := by
    change _ = 0 ∨ _ ≤ (shellSlab outer inner i b).upper i - _ ∧ _
    rw [shellSlab_normal_width]
    cases b
    · exact hLo i
    · exact hHi i
  rcases hSpan with h0 | ⟨hf, hp⟩
  · have he : S.finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu' := (S.mem_finsetCells_iff u).mp hu i
      omega
    rw [he]
    exact FiniteRegionTiling.empty P
  · refine fill S (fun j => ?_) ⟨i, hp⟩
    by_cases hj : j = i
    · subst j
      exact hf
    · change _ ≤ (shellSlab outer inner i b).upper j - _
      rw [shellSlab_transverse_width outer inner hj b]
      split
      · exact hWidth j
      · obtain ⟨hl, _, hh⟩ := hnested j
        exact (hWidth j).trans (by omega)

private theorem exists_macro_width (M : ℕ+) (a cutoff bound w : ℕ) (ha : 0 < a)
    (haM : Nat.ModEq (M : ℕ) a 1) (hw : w ≤ bound) :
    let K := (bound + cutoff + 2) * (M : ℕ)
    ∃ n : ℕ+, (n : ℕ) ≤ K ∧ w + cutoff ≤ a * (n : ℕ) ∧
      (M : ℤ) ∣ ((a * (n : ℕ) : ℕ) : ℤ) - (w : ℤ) := by
  let m := (bound + cutoff + 1) * (M : ℕ)
  have hm : bound + cutoff + 1 ≤ m := by
    simpa [m] using Nat.mul_le_mul_left (bound + cutoff + 1) M.pos
  let k := w % (M : ℕ) + m
  have hk : 0 < k := by dsimp only [k]; omega
  refine ⟨⟨k, hk⟩, ?_, ?_, ?_⟩
  · change k ≤ (bound + cutoff + 2) * (M : ℕ)
    rw [show bound + cutoff + 2 = (bound + cutoff + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hR := Nat.mod_lt w M.pos
    dsimp only [k, m]
    omega
  · have hka : k ≤ a * k := by simpa using Nat.mul_le_mul_right k ha
    change w + cutoff ≤ a * k
    exact (show w + cutoff ≤ k by dsimp only [k]; omega).trans hka
  · have hkm : Nat.ModEq (M : ℕ) w k := by
      show w % (M : ℕ) = k % (M : ℕ)
      simp [k, m, Nat.add_mod]
    have h := haM.mul hkm.symm
    rw [Nat.one_mul] at h
    exact (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.symm))

private theorem exists_bounded_macro_enlargement {P : Finset (Box 3)} (M : ℕ+) (a cutoff bound margin : ℕ)
    (ha : 0 < a) (haM : Nat.ModEq (M : ℕ) a 1)
    (fill : ∀ B : HalfOpenLatticeBox 3, (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      (∃ j, (M : ℤ) ∣ B.upper j - B.lower j) → FiniteRegionTiling P B.finsetCells)
    (ambient old : HalfOpenLatticeBox 3) (hN : old.IsNestedIn ambient)
    (hAmbient : ∀ j, (bound : ℤ) < ambient.upper j - ambient.lower j)
    (hWidth : ∀ j, ((max 1 cutoff : ℕ) : ℤ) ≤ old.upper j - old.lower j)
    (hBound : ∀ j, old.upper j - old.lower j ≤ (bound : ℤ)) :
    let K := (bound + cutoff + 2) * (M : ℕ)
    let E := a * K
    (∀ j, old.lower j = ambient.lower j ∨ ((margin + E : ℕ) : ℤ) ≤ old.lower j - ambient.lower j) →
    (∀ j, old.upper j = ambient.upper j ∨ ((margin + E : ℕ) : ℤ) ≤ ambient.upper j - old.upper j) →
    ∃ large : HalfOpenLatticeBox 3, old.IsNestedIn large ∧ large.IsNestedIn ambient ∧
      (∀ j, ∃ n : ℕ+, (n : ℕ) ≤ K ∧ large.upper j - large.lower j = ((a * (n : ℕ) : ℕ) : ℤ)) ∧
      (∀ j, old.lower j - large.lower j ≤ (E : ℤ) ∧ large.upper j - old.upper j ≤ (E : ℤ)) ∧
      (∀ j, large.lower j = ambient.lower j ∨ (margin : ℤ) ≤ large.lower j - ambient.lower j) ∧
      (∀ j, large.upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - large.upper j) ∧
      FiniteRegionTiling P (large.finsetCells \ old.finsetCells) := by
  intro K E hGapL hGapU
  let w (j : Fin 3) := (old.upper j - old.lower j).toNat
  have hw (j : Fin 3) : (w j : ℤ) = old.upper j - old.lower j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hN j).2.1)
  have hwB (j : Fin 3) : w j ≤ bound := Int.ofNat_le.mp ((hw j).symm ▸ hBound j)
  choose n hn hGrow hDiv using fun j => exists_macro_width M a cutoff bound (w j) ha haM (hwB j)
  let δ (j : Fin 3) : ℤ := ((a * (n j : ℕ) : ℕ) : ℤ) - w j
  have hδ (j : Fin 3) : (cutoff : ℤ) ≤ δ j ∧ δ j ≤ (E : ℤ) ∧ (M : ℤ) ∣ δ j := by
    refine ⟨?_, ?_, hDiv j⟩
    · have hg : (w j : ℤ) + cutoff ≤ ((a * (n j : ℕ) : ℕ) : ℤ) := by exact_mod_cast hGrow j
      unfold δ
      omega
    · have hg := Int.ofNat_le.mpr (Nat.mul_le_mul_left a (hn j))
      change ((a * (n j : ℕ) : ℕ) : ℤ) ≤ (E : ℤ) at hg
      unfold δ
      omega
  let large : HalfOpenLatticeBox 3 :=
    ⟨fun j => if old.upper j = ambient.upper j then old.lower j - δ j else old.lower j,
      fun j => if old.upper j = ambient.upper j then old.upper j else old.upper j + δ j⟩
  have hEnds (j : Fin 3) :
      (large.lower j = old.lower j - δ j ∧ large.upper j = old.upper j ∧ old.upper j = ambient.upper j) ∨
      (large.lower j = old.lower j ∧ large.upper j = old.upper j + δ j ∧ old.upper j ≠ ambient.upper j) := by
    by_cases hu : old.upper j = ambient.upper j
    · exact Or.inl ⟨by simp [large, hu], by simp [large, hu], hu⟩
    · exact Or.inr ⟨by simp [large, hu], by simp [large, hu], hu⟩
  have hEnlarge (j : Fin 3) : 0 ≤ old.lower j - large.lower j ∧ 0 ≤ large.upper j - old.upper j ∧
      old.lower j - large.lower j ≤ (E : ℤ) ∧ large.upper j - old.upper j ≤ (E : ℤ) := by
    obtain ⟨hD, hMax, _⟩ := hδ j
    rcases hEnds j with ⟨hl, hu, _⟩ | ⟨hl, hu, _⟩ <;> omega
  have hOld : old.IsNestedIn large := by
    intro j
    obtain ⟨hl, hu, _⟩ := hEnlarge j
    exact ⟨by omega, (hN j).2.1, by omega⟩
  have hLargeLo (j : Fin 3) : large.lower j = ambient.lower j ∨ (margin : ℤ) ≤ large.lower j - ambient.lower j := by
    rcases hEnds j with ⟨hl, _, hu⟩ | ⟨hl, _, _⟩
    · have hNe : old.lower j ≠ ambient.lower j := by
        have hA := hAmbient j
        have hB := hBound j
        omega
      have hd := (hδ j).2.1
      exact Or.inr (by have hg := (hGapL j).resolve_left hNe; omega)
    · rw [hl]
      exact (hGapL j).imp id (fun hg => by omega)
  have hLargeHi (j : Fin 3) : large.upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - large.upper j := by
    rcases hEnds j with ⟨_, hu, he⟩ | ⟨_, hu, he⟩
    · exact Or.inl (hu.trans he)
    · have hd := (hδ j).2.1
      exact Or.inr (by have hg := (hGapU j).resolve_left he; omega)
  have hAmbientN : large.IsNestedIn ambient := by
    intro j
    have hmid := hOld j
    refine ⟨?_, hmid.1.trans (hmid.2.1.trans hmid.2.2), ?_⟩
    · rcases hLargeLo j with hs | hs <;> omega
    · rcases hLargeHi j with hs | hs <;> omega
  have hShape (j : Fin 3) : large.upper j - large.lower j = ((a * (n j : ℕ) : ℕ) : ℤ) := by
    have hw' := hw j
    unfold δ at hEnds
    rcases hEnds j with ⟨hl, hu, _⟩ | ⟨hl, hu, _⟩ <;> omega
  refine ⟨large, hOld, hAmbientN, fun j => ⟨n j, hn j, hShape j⟩, fun j => (hEnlarge j).2.2,
    hLargeLo, hLargeHi, tile_periodicCollar (M : ℕ) cutoff fill large old hOld
      (fun j => (Int.ofNat_le.mpr (le_max_right 1 cutoff)).trans (hWidth j)) ?_ ?_⟩
  · intro j
    rcases hEnds j with ⟨hl, _, _⟩ | ⟨hl, _, _⟩ <;> rw [hl]
    · rw [sub_sub_cancel]
      exact Or.inr ⟨(hδ j).1, (hδ j).2.2⟩
    · exact Or.inl (sub_self _)
  · intro j
    rcases hEnds j with ⟨_, hu, _⟩ | ⟨_, hu, _⟩ <;> rw [hu]
    · exact Or.inl (sub_self _)
    · rw [add_sub_cancel_left]
      exact Or.inr ⟨(hδ j).1, (hδ j).2.2⟩

/-- Uniform positive zero-charge filling for bounded physical rectangles,
with their literal side lengths and any permitted boundary contacts. -/
theorem TwoAxisCondition.exists_boundedPhysicalHoleFiller_three_periodBound {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧ ∀ countBound bound : ℕ,
      ∃ margin gap room : ℕ, ∀ {ι : Type} [DecidableEq ι]
        (base : HalfOpenLatticeBox 2) (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
        (start : ℤ) (height : ℕ),
      (∀ j, (room : ℤ) ≤ base.upper j - base.lower j) → room ≤ height → ports.card ≤ countBound →
      Geometry minimum bound margin (gap : ℤ) start height base ports Q →
      finiteRegionCharge P (tailPrismCells start height base.finsetCells \ ports.biUnion (fun p => (Q p).finsetCells)) = 0 →
      FiniteRegionTiling P (tailPrismCells start height base.finsetCells \ ports.biUnion (fun p => (Q p).finsetCells)) := by
  classical
  obtain ⟨D, hD, macroFill⟩ := hP.exists_boundedMacroHoleFiller_three_uniform_scale
  obtain ⟨cutoff, collarFill⟩ := hP.exists_periodicAxisBoxTiling_uniform_threshold_three
  let threshold := max D (max 1 cutoff)
  refine ⟨threshold, hD.trans_le (le_max_left _ _), ?_⟩
  intro M hM hThreshold
  obtain ⟨A, _, macroFill⟩ := macroFill M hM ((le_max_left _ _).trans hThreshold)
  have collarFill := collarFill (M : ℕ) hM
  let a := (A + 1) * (M : ℕ) + 1
  have haA : A ≤ a := by
    have hh := Nat.mul_le_mul_left (A + 1) M.pos
    simp only [Nat.mul_one] at hh
    dsimp only [a]
    omega
  have ha : 0 < a := Nat.succ_pos _
  have haM : Nat.ModEq (M : ℕ) a 1 := by
    show a % (M : ℕ) = 1 % (M : ℕ)
    simp [a, Nat.add_mod]
  refine ⟨max 1 cutoff, (by omega), (le_max_right _ _).trans hThreshold, fun countBound bound => ?_⟩
  let K := (bound + cutoff + 2) * (M : ℕ)
  have hK : 0 < K := Nat.mul_pos (by omega) M.pos
  have hKd : (M : ℕ) ∣ K := dvd_mul_left _ _
  let E := a * K
  obtain ⟨margin, gap, width, heightMin, fill⟩ := macroFill a haA haM K countBound hK hKd E
  let room := max (bound + 1) (max width heightMin)
  refine ⟨margin + E, gap + 2 * E, room, ?_⟩
  intro ι inst base ports Q start height hRoom hHeight hCount hGeom hZero
  let ambient := tailPrismBox start height base
  have hRoomBound : bound + 1 ≤ room := le_max_left _ _
  have hWide : width ≤ room := (le_max_left _ _).trans (le_max_right _ _)
  have hTall : heightMin ≤ room := (le_max_right _ _).trans (le_max_right _ _)
  have hAmbient (j : Fin 3) : (bound : ℤ) < ambient.upper j - ambient.lower j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [ambient, tailPrismBox, Fin.cons_zero, add_sub_cancel_left]
      omega
    · simp only [ambient, tailPrismBox, Fin.cons_succ]
      have hh := hRoom k
      omega
  have hEnlarge (p : ι) (hp : p ∈ ports) := exists_bounded_macro_enlargement M a cutoff bound margin
    ha haM collarFill ambient (Q p) (hGeom.nested p hp) hAmbient (hGeom.thick p hp) (hGeom.bounded p hp)
    (hGeom.lowerGap p hp) (hGeom.upperGap p hp)
  choose large hOld hLarge hShape hExpand hLo hHi hTile using hEnlarge
  let R (p : ι) : HalfOpenLatticeBox 3 := if hp : p ∈ ports then large p hp else Q p
  have hR (p : ι) (hp : p ∈ ports) : R p = large p hp := dif_pos hp
  have hNew : Geometry a E margin (gap : ℤ) start height base ports R := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rw [hR p hp]; exact hLarge p hp
    · intro p hp j
      rw [hR p hp]
      obtain ⟨n, _, hn⟩ := hShape p hp j
      rw [hn]
      exact_mod_cast (show a ≤ a * (n : ℕ) from by simpa using Nat.mul_le_mul_left a n.pos)
    · intro p hp j
      rw [hR p hp]
      obtain ⟨n, hK', hn⟩ := hShape p hp j
      rw [hn]
      exact_mod_cast Nat.mul_le_mul_left a hK'
    · intro p hp j; rw [hR p hp]; exact hLo p hp j
    · intro p hp j; rw [hR p hp]; exact hHi p hp j
    · intro p hp q hq hpq
      rw [hR p hp, hR q hq]
      obtain ⟨j, hj⟩ := hGeom.separated p hp q hq hpq
      obtain ⟨hLp, hUp⟩ := hExpand p hp j
      obtain ⟨hLq, hUq⟩ := hExpand q hq j
      change (Q p).lower j - (large p hp).lower j ≤ (E : ℤ) at hLp
      change (large p hp).upper j - (Q p).upper j ≤ (E : ℤ) at hUp
      change (Q q).lower j - (large q hq).lower j ≤ (E : ℤ) at hLq
      change (large q hq).upper j - (Q q).upper j ≤ (E : ℤ) at hUq
      have hGapCast : ((gap + 2 * E : ℕ) : ℤ) = (gap : ℤ) + 2 * (E : ℤ) := by push_cast; rfl
      refine ⟨j, ?_⟩
      rcases hj with hj | hj
      · change (Q p).upper j + ((gap + 2 * E : ℕ) : ℤ) ≤ (Q q).lower j at hj
        rw [hGapCast] at hj
        exact Or.inl (by omega)
      · change (Q q).upper j + ((gap + 2 * E : ℕ) : ℤ) ≤ (Q p).lower j at hj
        rw [hGapCast] at hj
        exact Or.inr (by omega)
  let U := tailPrismCells start height base.finsetCells
  let V := ports.biUnion (fun p => (R p).finsetCells)
  let O := ports.biUnion (fun p => (Q p).finsetCells)
  have hNest (p : ι) (hp : p ∈ ports) : (Q p).finsetCells ⊆ (R p).finsetCells := by
    rw [hR p hp]
    exact (hOld p hp).finsetCells_subset
  have hOV : O ⊆ V := Finset.biUnion_mono fun p hp => hNest p hp
  have hVU : V ⊆ U := by
    dsimp only [V, U]
    rw [tailPrismCells_box]
    exact Finset.biUnion_subset.mpr fun p hp => (hNew.nested p hp).finsetCells_subset
  have hDisj := hNew.cells_pairwiseDisjoint (Int.natCast_nonneg _)
  have hShellCover : V \ O = ports.biUnion (fun p => (R p).finsetCells \ (Q p).finsetCells) := by
    ext u
    simp only [V, O, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨p, hp, hP⟩, hO⟩
      exact ⟨p, hp, hP, fun h => hO ⟨p, hp, h⟩⟩
    · rintro ⟨p, hp, hP, hO⟩
      refine ⟨⟨p, hp, hP⟩, ?_⟩
      rintro ⟨q, hq, hQ⟩
      by_cases hpq : p = q
      · subst q; exact hO hQ
      · exact Finset.disjoint_left.mp (hDisj hp hq hpq) hP (hNest q hq hQ)
  have hCollar : FiniteRegionTiling P (V \ O) := by
    rw [hShellCover]
    apply FiniteRegionTiling.biUnion ports (fun p => (R p).finsetCells \ (Q p).finsetCells)
    · intro p hp q hq hne
      exact (hDisj hp hq hne).mono Finset.sdiff_subset Finset.sdiff_subset
    · intro p hp; rw [hR p hp]; exact hTile p hp
  have hCharge := (finiteRegionCharge_sdiff_of_subset P V O hOV).symm.trans hCollar.charge_eq_zero
  have hZeroLarge : finiteRegionCharge P (U \ V) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset P U V hVU, sub_eq_zero.mp hCharge,
      ← finiteRegionCharge_sdiff_of_subset P U O (hOV.trans hVU)]
    exact hZero
  have hLargeFill : FiniteRegionTiling P (U \ V) := by
    refine fill base ports R start height (fun j => (Int.ofNat_le.mpr hWide).trans (hRoom j))
      (hTall.trans hHeight) hCount hNew ?_ hZeroLarge
    intro p hp j
    rw [hR p hp]
    exact hShape p hp j.succ
  exact FiniteRegionTiling.union_shells hOV hVU hLargeFill hCollar

theorem TwoAxisCondition.exists_boundedPhysicalHoleFiller_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧ ∀ countBound bound : ℕ,
      ∃ margin gap room : ℕ, ∀ {ι : Type} [DecidableEq ι]
        (base : HalfOpenLatticeBox 2) (ports : Finset ι) (Q : ι → HalfOpenLatticeBox 3)
        (start : ℤ) (height : ℕ),
      (∀ j, (room : ℤ) ≤ base.upper j - base.lower j) → room ≤ height → ports.card ≤ countBound →
      Geometry minimum bound margin (gap : ℤ) start height base ports Q →
      finiteRegionCharge P (tailPrismCells start height base.finsetCells \ ports.biUnion (fun p => (Q p).finsetCells)) = 0 →
      FiniteRegionTiling P (tailPrismCells start height base.finsetCells \ ports.biUnion (fun p => (Q p).finsetCells)) :=
  (hP.exists_boundedPhysicalHoleFiller_three_periodBound).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings


