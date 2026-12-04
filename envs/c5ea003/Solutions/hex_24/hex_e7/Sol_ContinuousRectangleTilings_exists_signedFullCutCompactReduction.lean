-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_signedFullCutCompactReduction
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:27:05.980679+00:00
-- url     : https://prove2.me/submissions/dfb73c69-6ade-4d8b-94dc-2e9968e71c3b

import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Theorems.hex_fe.hex_12.Thm_ContinuousRectangleTilings_VolumeGCDOne_exists_bounded_fat_phaseAnnulus
import Theorems.hex_37.hex_d5.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_bounded_guardedCompactInverse

/-!
# Exact compact-packet reduction

A compact carrier may be enlarged on a missed cut's own side. The
guard keeps exact orthant charges, including at literal boundary contact.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











namespace HalfOpenLatticeBox











end HalfOpenLatticeBox











private theorem nested_of_cells_subset_pos {d : ℕ} {B W : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) (hSub : B.finsetCells ⊆ W.finsetCells) :
    B.IsNestedIn W := by
  have hlo : B.lower ∈ B.finsetCells := (B.mem_finsetCells_iff _).mpr
    (fun i => ⟨le_rfl, hB i⟩)
  have htop : (fun i => B.upper i - 1) ∈ B.finsetCells := by
    apply (B.mem_finsetCells_iff _).mpr
    intro i
    change B.lower i ≤ B.upper i - 1 ∧ B.upper i - 1 < B.upper i
    have hi := hB i
    omega
  intro i
  have ha := (W.mem_finsetCells_iff _).mp (hSub hlo) i
  have hb := ((W.mem_finsetCells_iff _).mp (hSub htop) i).2
  change B.upper i - 1 < W.upper i at hb
  exact ⟨ha.1, (hB i).le, by omega⟩

















theorem IsFatCompactGrid.mono {P : Finset (Box 4)} {a b : ℤ}
    {R : ↥P} {B : HalfOpenLatticeBox 4} (h : IsFatCompactGrid b R B) (hab : a ≤ b) :
    IsFatCompactGrid a R B := by
  intro i
  obtain ⟨hw, hd, hlo, hup⟩ := h i
  exact ⟨hab.trans hw, hd, fun hh => hab.trans (hlo hh), fun hh => hab.trans (hup hh)⟩







/-- Either sign of a full-cut compact packet has an exact representation
by a bounded positive list of fat carriers with at most three cuts.
The index retains multiplicity when inverse shells of different pieces overlap. -/
theorem exists_signedFullCutCompactReduction_p2mProof_7c3b58480de4 {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), 0 < depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      (∀ i, depth ≤ -C.lower i ∧ depth ≤ C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, IsFatCompactGrid a (tile D) (B D) ∧ (∃ j, ¬ (B D).CrossesZero j) ∧
          ∀ i, C.lower i - collar < (B D).lower i ∧ (B D).upper i < C.upper i + collar) ∧
        ∀ σ, (∑ D ∈ S, orthantFragmentCharge P (B D).finsetCells σ) =
          if positive then orthantFragmentCharge P C.finsetCells σ
          else -orthantFragmentCharge P C.finsetCells σ := by
  classical
  have localInverse (j : Fin 4) := hP.exists_bounded_guardedCompactInverse M hMpos hM j a ha haM
  choose depth secondBound secondCollar hDepth hSecondCollar secondInverse using localInverse
  let maximumDepth := ∑ j : Fin 4, depth j
  let totalBound := ∑ j : Fin 4, secondBound j
  let totalCollar := ∑ j : Fin 4, secondCollar j
  have hDep (j : Fin 4) : depth j ≤ maximumDepth :=
    Finset.single_le_sum (fun k _ => ha.le.trans (hDepth k)) (Finset.mem_univ j)
  have hBd (j : Fin 4) : secondBound j ≤ totalBound :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hCol (j : Fin 4) : secondCollar j ≤ totalCollar :=
    Finset.single_le_sum (fun k _ => (hSecondCollar k).le) (Finset.mem_univ j)
  let b := roundUpMultiple M maximumDepth + 1
  obtain ⟨hBdvd, hBge, _⟩ := roundUpMultiple_spec hMpos maximumDepth
  have hdb (j : Fin 4) : depth j ≤ b := by
    have h := hDep j
    change depth j ≤ roundUpMultiple M maximumDepth + 1
    omega
  have hab : a ≤ b := (hDepth 0).trans (hdb 0)
  have hb : 0 < b := ha.trans_le hab
  have hbM : Int.ModEq (M : ℤ) b 1 := by
    simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr hBdvd).add (Int.ModEq.refl (1 : ℤ))
  obtain ⟨firstBound, firstCollar, firstInverse⟩ := hV.exists_bounded_fat_phaseAnnulus M hMpos hM b hb hbM
  let collar := |firstCollar| + totalCollar
  have hct : 0 < totalCollar := (hSecondCollar 0).trans_le (hCol 0)
  have hc : 0 < collar := by
    have h := abs_nonneg firstCollar
    change 0 < |firstCollar| + totalCollar
    omega
  have hMD : 0 < b * (1 + (M : ℤ)) := mul_pos hb (by positivity)
  refine ⟨b * (1 + (M : ℤ)), firstBound * max 1 totalBound, collar, hMD, hc, ?_⟩
  intro C R positive hInput hDiv
  obtain ⟨W, T, B, _, hWC, hTCount, _, hCover, hPieces, hCharge⟩ := firstInverse C R hInput hDiv
  have hMiss (D : AnchoredBox P) (hD : D ∈ T) : ∃ j, ¬ (B D).CrossesZero j := by
    by_contra! hh
    exact (hPieces D hD).2 (fun i => ⟨(hh i).1.le, (hh i).2⟩)
  have hNest (D : AnchoredBox P) (hD : D ∈ T) : (B D).IsNestedIn W := by
    apply nested_of_cells_subset_pos
    · intro i
      have h := (hPieces D hD).1 i
      omega
    · intro u hu
      have he : u ∈ T.biUnion (fun A => (B A).finsetCells) :=
        Finset.mem_biUnion.mpr ⟨D, hD, hu⟩
      rw [hCover] at he
      exact (Finset.mem_sdiff.mp he).1
  have hFirst : firstCollar ≤ |firstCollar| := le_abs_self _
  cases positive
  · refine ⟨AnchoredBox P, T, B, AnchoredBox.tile, ?_, ?_, ?_⟩
    · exact hTCount.trans (by simpa using Nat.mul_le_mul_left firstBound (le_max_left 1 totalBound))
    · intro D hD
      refine ⟨IsFatCompactGrid.mono (hPieces D hD).1 hab, hMiss D hD, ?_⟩
      intro i
      have hn := hNest D hD i
      have hs := hWC i
      change C.lower i - (|firstCollar| + totalCollar) < (B D).lower i ∧
        (B D).upper i < C.upper i + (|firstCollar| + totalCollar)
      omega
    · simpa using hCharge
  · have hMiss' (D : ↥T) := hMiss D.val D.property
    choose j hj using hMiss'
    have hSecond (D : ↥T) := secondInverse (j D) (B D.val) D.val.tile (hj D)
      (by
        intro i
        obtain ⟨hw, _, hlo, hhi⟩ := (hPieces D.val D.property).1 i
        have hda := hdb (j D)
        refine ⟨hda.trans hw, ?_, fun h => hab.trans (hlo h), fun h => hab.trans (hhi h)⟩
        intro hi
        have hneg := hi.1
        have hpos := hi.2
        exact ⟨hda.trans (by simpa only [abs_of_neg hneg] using hlo (ne_of_lt hneg)),
          hda.trans (by simpa only [abs_of_pos hpos] using hhi (ne_of_gt hpos))⟩)
      (fun i => ((hPieces D.val D.property).1 i).2.1)
    choose X U F hBX hGuard hJlo hJhi hFCol hUCount hFDisj hFCover hFat hInv using hSecond
    let S := T.attach.sigma U
    let newBox (D : Σ _ : ↥T, AnchoredBox P) := F D.1 D.2
    let newTile (D : Σ _ : ↥T, AnchoredBox P) := D.2.tile
    refine ⟨(Σ _ : ↥T, AnchoredBox P), S, newBox, newTile, ?_, ?_, ?_⟩
    · dsimp only [S]
      rw [Finset.card_sigma]
      calc
        (∑ D ∈ T.attach, (U D).card) ≤ ∑ _D ∈ T.attach, totalBound :=
          Finset.sum_le_sum (fun D _ => (hUCount D).trans (hBd (j D)))
        _ = T.card * totalBound := by simp
        _ ≤ firstBound * max 1 totalBound :=
          Nat.mul_le_mul hTCount (le_max_right 1 totalBound)
    · intro D hD
      have hMem : D.2 ∈ U D.1 := (Finset.mem_sigma.mp hD).2
      obtain ⟨hNest', hMiss', hfat⟩ := hFat D.1 D.2 hMem
      refine ⟨hfat, ⟨j D.1, hMiss'⟩, ?_⟩
      intro i
      have ha := hWC i
      have h1 := hNest D.1.val D.1.property i
      have hb := hFCol D.1 i
      have h2 := hNest' i
      have h3 := hCol (j D.1)
      change C.lower i - (|firstCollar| + totalCollar) < (F D.1 D.2).lower i ∧
        (F D.1 D.2).upper i < C.upper i + (|firstCollar| + totalCollar)
      omega
    · intro σ
      change (∑ D ∈ T.attach.sigma U, orthantFragmentCharge P (F D.1 D.2).finsetCells σ) =
        orthantFragmentCharge P C.finsetCells σ
      rw [Finset.sum_sigma]
      simp_rw [hInv]
      have hAttach := Finset.sum_attach T
        (fun A => orthantFragmentCharge P (B A).finsetCells σ)
      rw [Finset.sum_neg_distrib, hAttach, hCharge, neg_neg]









end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_signedFullCutCompactReduction_p2mProof_7c3b58480de4 := @ContinuousRectangleTilings.exists_signedFullCutCompactReduction_p2mProof_7c3b58480de4
