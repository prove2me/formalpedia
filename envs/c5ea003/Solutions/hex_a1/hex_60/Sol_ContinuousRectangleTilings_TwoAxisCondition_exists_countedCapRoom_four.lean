-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_countedCapRoom_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:05:47.450796+00:00
-- url     : https://prove2.me/submissions/94adb91c-a724-4cb5-9fb6-97897f31fb3c

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5c.hex_9a.Def_RectangleTilingsCountedCapRoom
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_fa.hex_b9.Def_RectangleTilingsCutAtlasReadback
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_b0.hex_6c.Def_RectangleTilingsCompressExteriorCharts
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Theorems.hex_c6.hex_d3.Thm_ContinuousRectangleTilings_exists_extendingDiagonalCapShoulder

/-! Build the finite compression atlas from a real chart and its marked holes. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.exists_markedCutAtlas {region : Finset (Site 3)} {fat : ℤ}
    (A : ExteriorFatChart fat region) (n : Fin A.count → ℕ)
    (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3) (N K : ℕ)
    (hN : A.count ≤ N) (hK : ∀ v, n v ≤ K) :
    ∃ cuts : Fin 3 → Finset ℤ,
      (∀ j, (cuts j).card ≤ 2 * (N + N * K)) ∧
      (∀ v, UsesCuts cuts (A.cell v)) ∧
      (∀ v p, UsesCuts cuts (H v p)) := by
  classical
  let index := Fin A.count ⊕ (Σ v : Fin A.count, Fin (n v))
  let box : index → HalfOpenLatticeBox 3 := Sum.elim A.cell (fun p => H p.1 p.2)
  let left (j : Fin 3) (i : index) := (box i).lower j
  let right (j : Fin 3) (i : index) := (box i).upper j
  let cuts (j : Fin 3) := Finset.univ.image (left j) ∪ Finset.univ.image (right j)
  have hInventory : Fintype.card (Σ v : Fin A.count, Fin (n v)) ≤ N * K := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin A.count, K := Finset.sum_le_sum (fun v _ => by simpa only [Fintype.card_fin] using hK v)
      _ = A.count * K := by simp
      _ ≤ N * K := Nat.mul_le_mul_right K hN
  have hIndex : Fintype.card index ≤ N + N * K := by
    change Fintype.card (Fin A.count ⊕ (Σ v : Fin A.count, Fin (n v))) ≤ N + N * K
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add hN hInventory
  have hCard (j : Fin 3) : (cuts j).card ≤ 2 * (N + N * K) := by
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (Finset.card_image_le.trans (by simpa using hIndex))
        (Finset.card_image_le.trans (by simpa using hIndex))).trans (by omega))
  have hCut (i : index) : UsesCuts cuts (box i) := by
    intro j
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem (left j) (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem (right j) (Finset.mem_univ i))⟩
  exact ⟨cuts, hCard, fun v => hCut (.inl v), fun v p => hCut (.inr ⟨v, p⟩)⟩

end ContinuousRectangleTilings

end

/-! Install several literal old fragments in each marked native chart cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each native receiver owns one full marked cell and a bounded finite
family of old boxes. Empty cells receive the genuinely empty inventory.
The installed global inventory has exactly the original physical union. -/
theorem ExteriorFatChart.install_markedHoleFamilies {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) {κ : Type} [Fintype κ]
    (mark : κ → Fin A.count) (hInj : Function.Injective mark)
    (nativeCount : κ → ℕ) (nativeHole : ∀ i, Fin (nativeCount i) → HalfOpenLatticeBox 3)
    (oldCount minimum oldBound clearance : ℕ)
    (hCount : ∀ i, nativeCount i ≤ oldCount)
    (hNest : ∀ i p, (nativeHole i p).IsNestedIn (A.cell (mark i)))
    (hWidth : ∀ i p j, (minimum : ℤ) ≤ (nativeHole i p).upper j - (nativeHole i p).lower j ∧
      (nativeHole i p).upper j - (nativeHole i p).lower j ≤ (oldBound : ℤ))
    (hClear : ∀ i p, A.HoleClear clearance (mark i) (nativeHole i p))
    (hSep : ∀ i, Pairwise fun p q => (nativeHole i p).SeparatedBy (nativeHole i q) (clearance : ℤ)) :
    ∃ (n : Fin A.count → ℕ) (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3),
      (∀ v, n v ≤ oldCount) ∧
      (∀ v p, (H v p).IsNestedIn (A.cell v)) ∧
      (∀ v p j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
        (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ v p, A.HoleClear clearance v (H v p)) ∧
      (∀ v, Pairwise fun p q => (H v p).SeparatedBy (H v q) (clearance : ℤ)) ∧
      (Finset.univ.biUnion fun v => Finset.univ.biUnion fun p => (H v p).finsetCells) =
        Finset.univ.biUnion (fun i => Finset.univ.biUnion fun p => (nativeHole i p).finsetCells) := by
  classical
  let family (i : κ) := Finset.univ.biUnion fun p => (nativeHole i p).finsetCells
  let regionAt (v : Fin A.count) := (Finset.univ.filter fun i => mark i = v).biUnion family
  have perCell (v : Fin A.count) : ∃ (n : ℕ) (H : Fin n → HalfOpenLatticeBox 3),
      n ≤ oldCount ∧ (Finset.univ.biUnion fun p => (H p).finsetCells) = regionAt v ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ p, A.HoleClear clearance v (H p)) ∧
      Pairwise (fun p q => (H p).SeparatedBy (H q) (clearance : ℤ)) := by
    by_cases h : ∃ i, mark i = v
    · obtain ⟨i, rfl⟩ := h
      have hs : (Finset.univ.filter fun k => mark k = mark i) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact hInj.eq_iff
      refine ⟨nativeCount i, nativeHole i, hCount i, ?_, hNest i, hWidth i, hClear i, hSep i⟩
      dsimp [regionAt]
      rw [hs, Finset.singleton_biUnion]
    · have hs : (Finset.univ.filter fun i => mark i = v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact h ⟨i, (Finset.mem_filter.mp hi).2⟩
      refine ⟨0, Fin.elim0, Nat.zero_le _, ?_, fun p => Fin.elim0 p,
        fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      dsimp [regionAt]
      rw [hs, Finset.biUnion_empty]
      simp
  choose n H hN hLiteral hNesting hThickness hClearance hSeparate using perCell
  refine ⟨n, H, hN, hNesting, hThickness, hClearance, hSeparate, ?_⟩
  ext x
  simp only [hLiteral, regionAt, family, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_filter, true_and]
  exact ⟨fun ⟨_, i, _, p, hx⟩ => ⟨i, p, hx⟩,
    fun ⟨i, p, hx⟩ => ⟨mark i, i, rfl, p, hx⟩⟩





end ContinuousRectangleTilings

end

/-! Put the excess width of a room into a finite set of periodic interior jumps. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











/-- A literal room interval can avoid every old cut while retaining any prescribed width. -/
theorem exists_capRoom_cutFreeInterval (levels : Finset ℤ) (N span : ℕ) (hCount : levels.card ≤ N)
    (low high : ℤ) (hWidth : ((endpointAvoidanceWidth N 1 span + 2 * span : ℕ) : ℤ) ≤ high - low) :
    ∃ a b : ℤ, low ≤ a ∧ b ≤ high ∧ b - a = (2 * (span : ℤ)) ∧
      ∀ z ∈ levels, z < a ∨ b < z := by
  obtain ⟨c, hl, hu, _, hAvoid⟩ := exists_residueCorrect_avoiding_endpoints levels N 1 span
    (low + (span : ℤ)) 0 hCount (by decide)
  push_cast at hWidth
  refine ⟨c - (span : ℤ), c + (span : ℤ), by omega, by omega, by omega, ?_⟩
  intro z hz
  have h := hAvoid z hz
  rcases (lt_abs.mp h) with h | h <;> omega

end ContinuousRectangleTilings

end

/-! Stretching a bounded physical cross-section adds at most its
original width to any literal outgoing fragment. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

noncomputable section

namespace ContinuousRectangleTilings



theorem intervalLength_le_of_strictMono (φ : ℤ → ℤ) (hφ : StrictMono φ) {a b : ℤ} (hab : a ≤ b) :
    b - a ≤ φ b - φ a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ φ u - φ a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have h := hφ (show u < u + 1 by omega)
    omega

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.SingleHoleContraction





end ContinuousRectangleTilings.SingleHoleContraction

end

/-! Make a bounded template of the marked room with enough slack for the real shoulders. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings





theorem exists_capRoomTemplate (M : ℕ+) (keep N expansion : ℕ) (hKeep : 0 < keep)
    (levels : Fin 3 → Finset ℤ) (hCount : ∀ j, (levels j).card ≤ N) (room : HalfOpenLatticeBox 3)
    (hRoom : ∀ j, (capRoomTemplateWidth (M : ℕ) keep N expansion : ℤ) ≤ room.upper j - room.lower j) :
    ∃ low high : Site 3, ∃ C : ∀ j, FiniteCutCompression (insert (low j) (insert (high j) (levels j))) M keep,
    let selected : HalfOpenLatticeBox 3 := ⟨low, high⟩
    let comp := compressCutBox C selected
    selected.IsNestedIn room ∧
    (∀ j, (keep : ℤ) ≤ comp.upper j - comp.lower j) ∧
    (∀ j z, z ∈ levels j → (C j).compressed z ≤ comp.lower j ∨ comp.upper j ≤ (C j).compressed z) ∧
    (∀ j, (C j).stretch (comp.lower j) = low j ∧ (C j).stretch (comp.upper j) = high j) ∧
    (∀ j, (expansion : ℤ) ≤ high j - low j - (comp.upper j - comp.lower j)) := by
  let span := capRoomTemplateSpan (M : ℕ) keep N expansion
  have get (j : Fin 3) := exists_capRoom_cutFreeInterval (levels j) N span (hCount j)
    (room.lower j) (room.upper j) (hRoom j)
  choose low high hL hH hSpan hFree using get
  let L (j : Fin 3) := insert (low j) (insert (high j) (levels j))
  let C (j : Fin 3) := Classical.choice (exists_finiteCutCompression (L j) M keep hKeep)
  let selected : HalfOpenLatticeBox 3 := ⟨low, high⟩
  let comp := compressCutBox C selected
  have hLo (j : Fin 3) : low j ∈ L j := Finset.mem_insert_self _ _
  have hHi (j : Fin 3) : high j ∈ L j := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSize (j : Fin 3) : (L j).card ≤ N + 2 := by
    have h := (Finset.card_insert_le (a := low j) (s := insert (high j) (levels j)))
    have h' := (Finset.card_insert_le (a := high j) (s := levels j))
    have hc := hCount j
    change (L j).card ≤ _ at h
    omega
  have hS : (keep : ℤ) + (expansion : ℤ) + ((M : ℕ) : ℤ) + (N + 2 : ℤ) * ((keep : ℤ) + (M : ℤ)) = span := by
    dsimp only [span, capRoomTemplateSpan]
    push_cast
    ring
  have hWide (j : Fin 3) : (keep : ℤ) ≤ high j - low j := by
    have hs := hSpan j
    have hNat : keep ≤ span := by dsimp only [span, capRoomTemplateSpan]; omega
    have h := Int.ofNat_le.mpr hNat
    omega
  have hOrd (j : Fin 3) : low j ≤ high j := by
    have h := hWide j
    have hN := Int.natCast_nonneg keep
    omega
  refine ⟨low, high, C, (fun j => ⟨hL j, hOrd j, hH j⟩), ?_, ?_, ?_, ?_⟩
  · intro j
    exact (le_min le_rfl (hWide j)).trans ((C j).distances _ (hLo j) _ (hHi j)
      (by have h := hWide j; have hn := Int.natCast_nonneg keep; omega)).1
  · intro j z hz
    have hzL : z ∈ L j := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
    rcases hFree j z hz with hl | hu
    · exact Or.inl (((C j).compressed_le_iff hzL (hLo j)).mpr hl.le)
    · exact Or.inr (((C j).compressed_le_iff (hHi j) hzL).mpr hu.le)
  · intro j
    exact ⟨(C j).recovers _ (hLo j), (C j).recovers _ (hHi j)⟩
  · intro j
    have hB : (L j).card * ((keep : ℤ) + (M : ℤ)) ≤ (N + 2 : ℤ) * ((keep : ℤ) + (M : ℤ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hSize j) (by positivity)
    have hl := ((C j).bounded _ (hLo j)).1
    have hu := ((C j).bounded _ (hHi j)).2
    have hs := hSpan j
    change (expansion : ℤ) ≤ high j - low j - ((C j).compressed (high j) - (C j).compressed (low j))
    omega

theorem AuxiliaryBasePrimitiveCover.exists_capRoomStretch {M width limit : ℕ} {U : Finset (Site 3)}
    (A : AuxiliaryBasePrimitiveCover M width limit U) (hWidth : 0 < width)
    (hFat : ∀ p j, (width : ℤ) ≤ (A.box p).upper j - (A.box p).lower j)
    (g : Fin 3 → ℤ → ℤ) (hg : ∀ j, StrictMono (g j)) (hM : ∀ j u, g j u ≡ u [ZMOD (M : ℤ)]) :
    ∃ D : AuxiliaryBasePrimitiveCover M width limit (stretchRegion g U), D.count = A.count ∧
      ∀ p j, (width : ℤ) ≤ (D.box p).upper j - (D.box p).lower j := by
  let B (p : Fin A.count) := stretchedLatticeBox g (A.box p)
  have hPos (p : Fin A.count) (j : Fin 3) : (A.box p).lower j < (A.box p).upper j :=
    lt_of_sub_pos ((Int.ofNat_lt.mpr hWidth).trans_le (hFat p j))
  have hFat' (p : Fin A.count) (j : Fin 3) : (width : ℤ) ≤ (B p).upper j - (B p).lower j :=
    (hFat p j).trans (intervalLength_le_of_strictMono _ (hg j) (hPos p j).le)
  have hPrim (p : Fin A.count) : AuxiliaryPeriodicPrimitive M width (B p) (A.normal p) := by
    let j := A.normal p
    refine ⟨hg j (hPos p j), ?_, fun j _ => hFat' p j⟩
    have h := (hM j ((A.box p).upper j)).sub (hM j ((A.box p).lower j))
    exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (A.geometry p).supportPeriod))
  have hDisjoint : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    intro p q hpq
    change Disjoint (stretchedLatticeBox g (A.box p)).finsetCells (stretchedLatticeBox g (A.box q)).finsetCells
    rw [← stretchRegion_box g hg, ← stretchRegion_box g hg]
    exact wireGridLiftCells_disjoint g hg (A.disjoint hpq)
  have hCover : Finset.univ.biUnion (fun p => (B p).finsetCells) = stretchRegion g U := by
    calc
      _ = Finset.univ.biUnion (fun p => stretchRegion g (A.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => (stretchRegion_box g hg (A.box p)).symm
      _ = stretchRegion g (Finset.univ.biUnion fun p => (A.box p).finsetCells) :=
        (stretchRegion_biUnion g _ _).symm
      _ = _ := congrArg (stretchRegion g) A.cover
  exact ⟨⟨A.count, A.count_le, B, A.normal, hPrim, hDisjoint, hCover⟩, rfl, hFat'⟩

end ContinuousRectangleTilings

end

/-! Compile the cap's auxiliary core around an actual family of enlarged
array collars in one retained chart cell. -/

set_option autoImplicit false
set_option maxHeartbeats 9600000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem exists_uniform_markedCapAuxiliaryCover (M : ℕ+) (primitiveWidth : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ chartCount K bound : ℕ, ∃ fat clear limit : ℕ, 0 < fat ∧
    ∀ {core : Finset (Site 3)} (A : ExteriorFatChart fat core) (mark : Fin A.count)
      (n : ℕ) (E : Fin n → HalfOpenLatticeBox 3),
    let shell := core \ Finset.univ.biUnion (fun p => (E p).finsetCells)
    A.count ≤ chartCount → n ≤ K →
    (∀ p, (E p).IsNestedIn (A.cell mark)) →
    (∀ p j, (minimum : ℤ) ≤ (E p).upper j - (E p).lower j ∧
      (E p).upper j - (E p).lower j ≤ (bound : ℤ)) →
    (∀ p, A.HoleClear clear mark (E p)) →
    Pairwise (fun p q => (E p).SeparatedBy (E q) (clear : ℤ)) →
    finiteRegionCharge (periodPalette M) shell = 0 →
    ∃ C : AuxiliaryBasePrimitiveCover M primitiveWidth limit shell,
      ∀ p j, (primitiveWidth : ℤ) ≤ (C.box p).upper j - (C.box p).lower j := by
  obtain ⟨minimum, hMin, build⟩ := exists_uniform_chartAuxiliaryCover M primitiveWidth
  refine ⟨minimum, hMin, ?_⟩
  intro chartCount K bound
  let levelCount := 2 * (chartCount + chartCount * K)
  obtain ⟨fat, clear, limit, hFat, _, fill⟩ := build chartCount K bound levelCount
  refine ⟨fat, clear, limit, hFat, ?_⟩
  intro core A mark n E shell hCount hn hNested hSize hClear hApart hZero
  let room (_ : Unit) (p : Fin n) := E p
  obtain ⟨counts, D, hCountD, hND, hSizeD, hClearD, hApartD, hExact⟩ := A.install_markedHoleFamilies
    (fun _ : Unit => mark) (fun u v _ => Subsingleton.elim u v) (fun _ : Unit => n) room K minimum bound clear
    (fun _ => hn) (fun _ => hNested) (fun _ => hSize) (fun _ => hClear) (fun _ _ _ h => hApart h)
  obtain ⟨levels, hLevels, hCells, hHoles⟩ := A.exists_markedCutAtlas counts D chartCount K hCount hCountD
  have hRegion : core \ Finset.univ.biUnion (fun v => Finset.univ.biUnion fun p => (D v p).finsetCells) = shell := by
    rw [hExact]
    simp only [Finset.univ_unique, Finset.singleton_biUnion, room, shell]
  obtain ⟨C, hC⟩ := fill A counts D levels hCount hCountD hND hSizeD hClearD hApartD hLevels hCells hHoles
    (hRegion.symm ▸ hZero)
  exact ⟨C.castRegion hRegion, hC⟩

end ContinuousRectangleTilings

end

/-! Select the cap primitive count before the late physical shoulder width. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical BigOperators



private theorem capShoulder_periodCharge (M : ℕ+) (R : HalfOpenLatticeBox 3)
    (hR : ∀ j, R.lower j ≤ R.upper j) :
    finiteRegionCharge (periodPalette M) (capShoulderBox R (M : ℕ)).finsetCells =
      finiteRegionCharge (periodPalette M) R.finsetCells := by
  let O := capShoulderBox R (M : ℕ)
  have hOrd (j : Fin 3) : O.lower j ≤ O.upper j := by
    have h := hR j
    have hM := Int.natCast_nonneg (M : ℕ)
    change R.lower j - (M : ℤ) ≤ R.upper j + (M : ℤ)
    omega
  have hPhase (j : Fin 3) : O.lower j ≡ R.lower j [ZMOD (M : ℤ)] := by
    change R.lower j - (M : ℤ) ≡ R.lower j [ZMOD (M : ℤ)]
    simpa only [sub_zero] using (Int.ModEq.refl (R.lower j)).sub (Int.modEq_zero_iff_dvd.mpr (dvd_refl (M : ℤ)))
  have hLength (j : Fin 3) : Nat.ModEq (M : ℕ) (latticeBoxSideLengths O j) (latticeBoxSideLengths R j) := by
    apply Int.natCast_modEq_iff.mp
    change (((O.upper j - O.lower j).toNat : ℕ) : ℤ) ≡ (((R.upper j - R.lower j).toNat : ℕ) : ℤ) [ZMOD (M : ℤ)]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hOrd j)), Int.toNat_of_nonneg (sub_nonneg.mpr (hR j))]
    have hu : O.upper j ≡ R.upper j [ZMOD (M : ℤ)] := by
      change R.upper j + (M : ℤ) ≡ R.upper j [ZMOD (M : ℤ)]
      simpa only [add_zero] using (Int.ModEq.refl (R.upper j)).add (Int.modEq_zero_iff_dvd.mpr (dvd_refl (M : ℤ)))
    exact hu.sub (hPhase j)
  have h := (periodPalette_twoAxisCondition M).finiteRegionCharge_eq_of_box_modEq_three (M : ℕ)
    (periodPalette_side_dvd M) O.lower R.lower (latticeBoxSideLengths O) (latticeBoxSideLengths R) hPhase hLength
  rwa [runGeometryBox_sideLengths_eq O hOrd, runGeometryBox_sideLengths_eq R hR] at h

/-- Only a bounded compressed template is tiled. Each late shoulder uses up
periodic stretch inside its own tiny template lane, leaving the exact chart
and marked arrays unchanged at all the relevant faces. -/
theorem TwoAxisCondition.exists_countedCapRoom_four_p2mProof_848a9db1f18f {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ)) (movie : Fin 4) (width : ℕ) (hWidth : 0 < width) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale ≥ minimum, Nat.ModEq (M : ℕ) scale 1 →
    ∀ oldCount chartCount : ℕ, ∃ K fat limit : ℕ, 0 < fat ∧
    ∀ arrayGap : ℕ, ∀ W ≥ (M : ℕ), (M : ℕ) ∣ W → ∃ roomFloor : ℕ,
    ∀ {ι : Type} (base : HalfOpenLatticeBox 3) (I : Finset ι) (E : ι → HalfOpenLatticeBox 3),
    let V := base.finsetCells \ I.biUnion fun p => (E p).finsetCells
    I.card ≤ oldCount → (∀ p ∈ I, (E p).IsNestedIn base) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) V = 0 →
    ∀ (chart : ExteriorFatChart fat V) (mark : Fin chart.count) (room : HalfOpenLatticeBox 3) (height : ℕ),
    chart.count ≤ chartCount → room.IsNestedIn (chart.cell mark) →
    (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) →
    ∃ n ≤ K, ∃ a : Fin n → Atom P,
    let box := fun p => arrayFootprint movie (a p) scale
    let outer := fun p => ambientColumnCollar room (box p) W
    (∀ p, (a p).height = height) ∧
    (∀ p j, room.lower j + ((W + arrayGap + 1 : ℕ) : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + ((W + arrayGap + 1 : ℕ) : ℤ) ≤ room.upper j) ∧
    Pairwise (fun p q => (box p).SeparatedBy (box q) ((2 * W + arrayGap : ℕ) : ℤ)) ∧
    ∃ H : AuxiliaryBasePrimitiveCover M width limit (V \ Finset.univ.biUnion (fun p => (outer p).finsetCells)),
      0 < H.count ∧ ∀ p j, (width : ℤ) ≤ (H.box p).upper j - (H.box p).lower j := by
  obtain ⟨minimum, hMinimum, compiler⟩ := exists_uniform_markedCapAuxiliaryCover M width
  refine ⟨minimum, hMinimum, ?_⟩
  intro scale hScale hPhase oldCount chartCount
  obtain ⟨K, select⟩ := exists_uniform_outerCapArrays_diagonal_in_room M movie hM oldCount
  let smallBound := scale * (M : ℕ) + 2 * (M : ℕ)
  obtain ⟨fat, clear, limit, hFat, build⟩ := compiler chartCount K smallBound
  refine ⟨K, fat, limit, hFat, ?_⟩
  intro arrayGap W hW hPeriod
  let earlyGap := 2 * (M : ℕ) + clear + arrayGap + 1
  let keep := max fat (footprintPackingWidth (M : ℕ) scale earlyGap K)
  let N := 2 * chartCount + (oldCount + oldCount + 2)
  let expansion := 2 * K * (W - (M : ℕ))
  let roomFloor := capRoomTemplateWidth (M : ℕ) keep N expansion
  refine ⟨roomFloor, ?_⟩
  intro ι base I E V hCount hNest hApart hZero chart mark room height hChart hRoom hSize
  obtain ⟨cuts, hCutsCard, hCells, _⟩ := chart.exists_markedCutAtlas (fun _ => 0)
    (fun _ => Fin.elim0) chartCount 0 hChart (fun _ => le_rfl)
  let levels (j : Fin 3) := cuts j ∪ (I.image (fun p => (E p).lower j) ∪ I.image (fun p => (E p).upper j)) ∪
    ({base.lower j, base.upper j} : Finset ℤ)
  have hLevels (j : Fin 3) : (levels j).card ≤ N := by
    have h0 := hCutsCard j
    have h1 := Finset.card_image_le (s := I) (f := fun p => (E p).lower j)
    have h2 := Finset.card_image_le (s := I) (f := fun p => (E p).upper j)
    have h3 := Finset.card_union_le (I.image (fun p => (E p).lower j)) (I.image (fun p => (E p).upper j))
    have h4 := Finset.card_union_le (cuts j) (I.image (fun p => (E p).lower j) ∪ I.image (fun p => (E p).upper j))
    have h5 : ({base.lower j, base.upper j} : Finset ℤ).card ≤ 2 :=
      (Finset.card_insert_le (a := base.lower j) (s := {base.upper j})).trans (by simp)
    have h6 := Finset.card_union_le (cuts j ∪ (I.image (fun p => (E p).lower j) ∪ I.image (fun p => (E p).upper j)))
      ({base.lower j, base.upper j} : Finset ℤ)
    change (levels j).card ≤ _ at h6
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    dsimp only [N]
    omega
  obtain ⟨low, high, C, hSelection, hCompSize, hCutFree, hRead, hExtra⟩ :=
    exists_capRoomTemplate M keep N expansion (hFat.trans_le (le_max_left _ _)) levels hLevels room hSize
  let L (j : Fin 3) := insert (low j) (insert (high j) (levels j))
  let oldCut (j : Fin 3) {u : ℤ} (hu : u ∈ levels j) : u ∈ L j :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  have hCellLevel (v : Fin chart.count) : UsesCuts levels (chart.cell v) := by
    intro j
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (hCells v j).1),
      Finset.mem_union_left _ (Finset.mem_union_left _ (hCells v j).2)⟩
  have hCellCuts (v : Fin chart.count) : UsesCuts L (chart.cell v) := fun j =>
    ⟨oldCut j (hCellLevel v j).1, oldCut j (hCellLevel v j).2⟩
  have hBCut : UsesCuts L base := fun j => ⟨oldCut j (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
    oldCut j (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  have hECut (p : ι) (hp : p ∈ I) : UsesCuts L (E p) := fun j =>
    ⟨oldCut j (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p => (E p).lower j) hp)))),
     oldCut j (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p => (E p).upper j) hp))))⟩
  let selected : HalfOpenLatticeBox 3 := ⟨low, high⟩
  let comp := compressCutBox C selected
  have hSCut : UsesCuts L selected := fun _ =>
    ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  let compressed := Finset.univ.biUnion fun v => (compressCutBox C (chart.cell v)).finsetCells
  let chart' : ExteriorFatChart fat compressed := chart.compressCuts C (Int.ofNat_lt.mpr hFat)
    (Int.ofNat_le.mpr (le_max_left _ _)) hCellCuts
  let base' := compressCutBox C base
  let old' (p : ι) := compressCutBox C (E p)
  let V' := base'.finsetCells \ I.biUnion fun p => (old' p).finsetCells
  let f (j : Fin 3) := (C j).stretch
  have hf : ∀ j, StrictMono (f j) := fun j => (C j).mono
  have hRead' (j : Fin 3) : f j (comp.lower j) = low j ∧ f j (comp.upper j) = high j := hRead j
  have hv' : stretchRegion f V' = V := by
    dsimp only [V', base', old', V]
    rw [stretchRegion_sdiff f hf, stretch_compressed_cutFamily C I E hECut,
      stretchRegion_box f hf, stretched_compressCutBox C base hBCut]
  have hChart' : compressed = V' := by
    have hEq : stretchRegion f compressed = stretchRegion f V' := by
      rw [hv']
      exact chart.stretch_compressed_chart C hCellCuts
    exact Finset.Subset.antisymm ((stretchRegion_subset_iff f hf _ _).mp hEq.le)
      ((stretchRegion_subset_iff f hf _ _).mp hEq.ge)
  have hNest' (p : ι) (hp : p ∈ I) : (old' p).IsNestedIn base' :=
    compressCutBox_nested C (hECut p hp) hBCut (hNest p hp)
  have hPair' : (I : Set ι).PairwiseDisjoint fun p => (old' p).finsetCells := by
    intro p hp q hq hne
    apply (stretchRegion_disjoint_iff f hf _ _).mp
    rw [stretchRegion_box f hf, stretchRegion_box f hf, stretched_compressCutBox C _ (hECut p hp),
      stretched_compressCutBox C _ (hECut q hq)]
    exact hApart hp hq hne
  have hDiv (R : Box 3) (hR : R ∈ ContinuousRectangleTilings.deleteAxisPalette P movie) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hBaseOrd (j : Fin 3) : base.lower j ≤ base.upper j := by
    let u := (chart.cell mark).lower
    have hu : u ∈ (chart.cell mark).finsetCells := ((chart.cell mark).mem_finsetCells_iff u).mpr fun k =>
      ⟨le_rfl, lt_of_sub_pos ((Int.ofNat_lt.mpr hFat).trans_le (chart.width mark k))⟩
    have hb := (base.mem_finsetCells_iff u).mp (Finset.sdiff_subset (chart.cell_subset mark hu)) j
    exact hb.1.trans hb.2.le
  have hZ' : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) V' = 0 := by
    change finiteRegionCharge _ (base'.finsetCells \ I.biUnion (fun p => (old' p).finsetCells)) = 0
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr fun p hp => (hNest' p hp).finsetCells_subset),
      finiteRegionCharge_compressCutBox_eq C (hP.deleteAxisPalette movie) hDiv hBCut hBaseOrd,
      finiteRegionCharge_compressed_cutFamily_eq C (hP.deleteAxisPalette movie) hDiv I E hECut
        (fun p hp j => (hNest p hp j).2.1) hApart,
      ← finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr fun p hp => (hNest p hp).finsetCells_subset)]
    exact hZero
  have hCompNest : comp.IsNestedIn (chart'.cell mark) :=
    compressCutBox_nested C hSCut (hCellCuts mark) (fun j => ⟨(hRoom j).1.trans (hSelection j).1,
      (hSelection j).2.1, (hSelection j).2.2.trans (hRoom j).2.2⟩)
  have hCompSub : comp.finsetCells ⊆ V' := hCompNest.finsetCells_subset.trans (hChart' ▸ chart'.cell_subset mark)
  have hPack (j : Fin 3) : (footprintPackingWidth (M : ℕ) scale earlyGap K : ℤ) ≤ comp.upper j - comp.lower j :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans (hCompSize j)
  obtain ⟨n, hn, a, hHeight, hInset, hOrder, hCharge⟩ :=
    select base' I old' hCount hNest' hPair' hZ' scale earlyGap height comp hPhase hPack hCompSub
  let B (p : Fin n) := arrayFootprint movie (a p) scale
  let O (p : Fin n) := capShoulderBox (B p) (M : ℕ)
  have hBoxWidth (p : Fin n) (j : Fin 3) :
      (scale : ℤ) ≤ (B p).upper j - (B p).lower j ∧ (B p).upper j - (B p).lower j ≤ ((scale * (M : ℕ) : ℕ) : ℤ) := by
    have hS := (deleteAxisBox movie (a p).tile.val j).pos
    have hT := Nat.le_of_dvd M.pos (hM _ (a p).tile.property (movie.succAbove j))
    change (scale : ℤ) ≤ (arrayFootprint movie (a p) scale).upper j - (arrayFootprint movie (a p) scale).lower j ∧
      _ ≤ ((scale * (M : ℕ) : ℕ) : ℤ)
    rw [arrayFootprint_width]
    exact ⟨Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ hS), Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hT)⟩
  have hP0 (p : Fin n) (j : Fin 3) : (B p).lower j < (B p).upper j :=
    lt_of_sub_pos ((Int.ofNat_lt.mpr (hMinimum.trans_le hScale)).trans_le (hBoxWidth p j).1)
  have hGap (j : Fin 3) (p : Fin n) : comp.lower j + (clear : ℤ) ≤ (O p).lower j ∧
      (O p).upper j + (clear : ℤ) ≤ comp.upper j := by
    obtain ⟨hl, hu⟩ := hInset p j
    change comp.lower j + (earlyGap : ℤ) ≤ (B p).lower j at hl
    change (B p).upper j + (earlyGap : ℤ) ≤ comp.upper j at hu
    have he : (earlyGap : ℤ) = 2 * (M : ℤ) + clear + arrayGap + 1 := by dsimp only [earlyGap]; push_cast; ring
    have hM' := Int.natCast_nonneg (M : ℕ)
    have ha := Int.natCast_nonneg arrayGap
    change _ ≤ (B p).lower j - (M : ℤ) ∧ (B p).upper j + (M : ℤ) + (clear : ℤ) ≤ _
    exact ⟨by omega, by omega⟩
  have hNear (p : Fin n) : (O p).IsNestedIn comp := by
    intro k
    obtain ⟨hl, hu⟩ := hGap k p
    have hc := Int.natCast_nonneg clear
    have hM' := Int.natCast_nonneg (M : ℕ)
    have hp := hP0 p k
    change comp.lower k + (clear : ℤ) ≤ (B p).lower k - (M : ℤ) at hl
    change (B p).upper k + (M : ℤ) + (clear : ℤ) ≤ comp.upper k at hu
    change comp.lower k ≤ (B p).lower k - (M : ℤ) ∧
      (B p).lower k - (M : ℤ) ≤ (B p).upper k + (M : ℤ) ∧
      (B p).upper k + (M : ℤ) ≤ comp.upper k
    exact ⟨by omega, by omega, by omega⟩
  have hOPair : Pairwise fun p q => (O p).SeparatedBy (O q) (clear : ℤ) := by
    have ordered (p q : Fin n) (hpq : p.val < q.val) : (O p).upper 0 + (clear : ℤ) ≤ (O q).lower 0 := by
      have ho := hOrder p q hpq 0
      have he : (earlyGap : ℤ) = 2 * (M : ℤ) + clear + arrayGap + 1 := by dsimp only [earlyGap]; push_cast; ring
      have ha := Int.natCast_nonneg arrayGap
      change (B p).upper 0 + (earlyGap : ℤ) ≤ (B q).lower 0 at ho
      change (B p).upper 0 + (M : ℤ) + (clear : ℤ) ≤ (B q).lower 0 - (M : ℤ)
      omega
    intro p q hpq
    rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h)) with h | h
    · exact ⟨0, Or.inl (ordered p q h)⟩
    · exact ⟨0, Or.inr (ordered q p h)⟩
  have hSmallSize (p : Fin n) (j : Fin 3) : (minimum : ℤ) ≤ (O p).upper j - (O p).lower j ∧
      (O p).upper j - (O p).lower j ≤ (smallBound : ℤ) := by
    have hw := hBoxWidth p j
    have hs := Int.ofNat_le.mpr hScale
    have hm := Int.natCast_nonneg (M : ℕ)
    change _ ≤ ((B p).upper j + (M : ℤ)) - ((B p).lower j - (M : ℤ)) ∧
      ((B p).upper j + (M : ℤ)) - ((B p).lower j - (M : ℤ)) ≤ _
    dsimp only [smallBound]
    push_cast
    exact ⟨by omega, by omega⟩
  have hNeutral : finiteRegionCharge (periodPalette M) (compressed \ Finset.univ.biUnion (fun p => (O p).finsetCells)) = 0 := by
    have hSub : (Finset.univ.biUnion fun p => (O p).finsetCells) ⊆ compressed :=
      Finset.biUnion_subset.mpr fun p _ => ((hNear p).finsetCells_subset.trans hCompNest.finsetCells_subset).trans
        (chart'.cell_subset mark)
    have hDisO : (Set.univ : Set (Fin n)).PairwiseDisjoint (fun p => (O p).finsetCells) :=
      fun _ _ _ _ h => (hOPair h).disjoint_finsetCells (Int.natCast_nonneg clear)
    have hDisB : (Set.univ : Set (Fin n)).PairwiseDisjoint (fun p => (B p).finsetCells) := by
      intro p _ q _ hn
      apply (hDisO (Set.mem_univ _) (Set.mem_univ _) hn).mono
      · exact (show (B p).IsNestedIn (O p) from fun j => by
          have hp := hP0 p j; have hm := Int.natCast_nonneg (M : ℕ)
          change (B p).lower j - (M : ℤ) ≤ _ ∧ _ ≤ _ ∧ _ ≤ (B p).upper j + (M : ℤ)
          omega).finsetCells_subset
      · exact (show (B q).IsNestedIn (O q) from fun j => by
          have hp := hP0 q j; have hm := Int.natCast_nonneg (M : ℕ)
          change (B q).lower j - (M : ℤ) ≤ _ ∧ _ ≤ _ ∧ _ ≤ (B q).upper j + (M : ℤ)
          omega).finsetCells_subset
    have hEq : finiteRegionCharge (periodPalette M) (Finset.univ.biUnion (fun p => (O p).finsetCells)) =
        finiteRegionCharge (periodPalette M) (Finset.univ.biUnion (fun p => (B p).finsetCells)) := by
      unfold finiteRegionCharge
      rw [Finset.sum_biUnion (by simpa only [Finset.coe_univ] using hDisO),
        Finset.sum_biUnion (by simpa only [Finset.coe_univ] using hDisB)]
      exact Finset.sum_congr rfl (fun p _ => capShoulder_periodCharge M (B p) (fun j => (hP0 p j).le))
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub, hEq, hCharge, hChart', sub_self]
  obtain ⟨H, hHW⟩ := build chart' mark n O hChart hn
    (fun p j => ⟨(hCompNest j).1.trans (hNear p j).1, (hNear p j).2.1,
      (hNear p j).2.2.trans (hCompNest j).2.2⟩) hSmallSize
    (fun p j => ⟨Or.inr (by have h := (hGap j p).1; have := (hCompNest j).1; omega),
      Or.inr (by have h := (hGap j p).2; have := (hCompNest j).2.2; omega)⟩) hOPair hNeutral
  -- Stretch the same bounded template cover in its reserved physical room.
  have hRoomPos (j : Fin 3) : comp.lower j < comp.upper j := by
    have h := hCompSize j
    exact lt_of_sub_pos ((Int.ofNat_lt.mpr (hFat.trans_le (le_max_left _ _))).trans_le h)
  have hExtra' (j : Fin 3) : (2 * (n : ℤ)) * ((W : ℤ) - (M : ℤ)) ≤
      f j (comp.upper j) - f j (comp.lower j) - (comp.upper j - comp.lower j) := by
    rw [(hRead' j).1, (hRead' j).2]
    have hh : (2 * (n : ℤ)) * ((W : ℤ) - (M : ℤ)) ≤ (expansion : ℤ) := by
      dsimp only [expansion]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hW]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hn) (by decide))
        (sub_nonneg.mpr (Int.ofNat_le.mpr hW))
    exact hh.trans (hExtra j)
  have hWP : (M : ℤ) ∣ (W : ℤ) - (M : ℤ) := dvd_sub (by exact_mod_cast hPeriod) (dvd_refl _)
  have hStrictInset (p : Fin n) (j : Fin 3) : comp.lower j < (B p).lower j - (M : ℤ) ∧
      (B p).upper j + (M : ℤ) < comp.upper j := by
    have hl := (hInset p j).1
    have hu := (hInset p j).2
    change comp.lower j + (earlyGap : ℤ) ≤ (B p).lower j at hl
    change (B p).upper j + (earlyGap : ℤ) ≤ comp.upper j at hu
    have hE : (M : ℤ) < earlyGap := Int.ofNat_lt.mpr (by dsimp only [earlyGap]; omega)
    omega
  have hOrder' (p q : Fin n) (h : p.val < q.val) (j : Fin 3) :
      (B p).upper j + (M : ℤ) ≤ (B q).lower j - (M : ℤ) := by
    have h := hOrder p q h j
    change (B p).upper j + (earlyGap : ℤ) ≤ (B q).lower j at h
    have he : 2 * (M : ℤ) ≤ earlyGap := by exact_mod_cast (show 2 * (M : ℕ) ≤ earlyGap by dsimp only [earlyGap]; omega)
    omega
  obtain ⟨g, hg, hGphase, hGedge, hGrow⟩ := exists_extendingDiagonalCapShoulder M n B comp.lower comp.upper
    hRoomPos f hf (fun j => (C j).phase) (M : ℤ) (W : ℤ) (Int.ofNat_lt.mpr M.pos)
    (Int.ofNat_le.mpr hW) hWP hStrictInset hP0 hOrder' hExtra'
  let placed (p : Fin n) : Atom P := {a p with anchor := fun j => g j ((B p).lower j)}
  have hFoot (p : Fin n) : arrayFootprint movie (placed p) scale = stretchedLatticeBox g (B p) := by
    apply HalfOpenLatticeBox.ext
    · rfl
    · funext j
      have hw := arrayFootprint_width movie (placed p) scale j
      have hw' := arrayFootprint_width movie (a p) scale j
      have h := (hGrow p j).1
      change (arrayFootprint movie (placed p) scale).upper j = g j ((B p).upper j)
      change (arrayFootprint movie (placed p) scale).upper j - g j ((B p).lower j) = _ at hw
      change (B p).upper j - (B p).lower j = ((scale * (deleteAxisBox movie (a p).tile.val j : ℕ) : ℕ) : ℤ) at hw'
      change _ = ((scale * (deleteAxisBox movie (a p).tile.val j : ℕ) : ℕ) : ℤ) at hw
      omega
  have hRealMargin (p : Fin n) (j : Fin 3) :
      room.lower j + ((W + arrayGap + 1 : ℕ) : ℤ) ≤ (arrayFootprint movie (placed p) scale).lower j ∧
      (arrayFootprint movie (placed p) scale).upper j + ((W + arrayGap + 1 : ℕ) : ℤ) ≤ room.upper j := by
    have hl := (hInset p j).1
    have hu := (hInset p j).2
    have hG := hGrow p j
    have h0 := (hSelection j).1
    have h1 := (hSelection j).2.2
    change room.lower j ≤ low j at h0
    change high j ≤ room.upper j at h1
    have hL := hGedge j (comp.lower j) (Or.inl le_rfl)
    have hU := hGedge j (comp.upper j) (Or.inr le_rfl)
    rw [(hRead' j).1] at hL
    rw [(hRead' j).2] at hU
    have hx := intervalLength_le_of_strictMono _ (hg j) (hNear p j).1
    have hy := intervalLength_le_of_strictMono _ (hg j) (hNear p j).2.2
    change g j ((B p).lower j - (M : ℤ)) - g j (comp.lower j) ≥ (B p).lower j - (M : ℤ) - comp.lower j at hx
    change g j (comp.upper j) - g j ((B p).upper j + (M : ℤ)) ≥ comp.upper j - ((B p).upper j + (M : ℤ)) at hy
    change comp.lower j + (earlyGap : ℤ) ≤ (B p).lower j at hl
    change (B p).upper j + (earlyGap : ℤ) ≤ comp.upper j at hu
    have he : (earlyGap : ℤ) = 2 * (M : ℤ) + clear + arrayGap + 1 := by dsimp only [earlyGap]; push_cast; ring
    have hm := Int.natCast_nonneg (M : ℕ)
    have hc := Int.natCast_nonneg clear
    rw [hG.2.1, hL] at hx
    rw [hG.2.2, hU] at hy
    rw [hFoot]
    change _ ≤ g j ((B p).lower j) ∧ g j ((B p).upper j) + _ ≤ _
    push_cast
    exact ⟨by omega, by omega⟩
  have hOuter (p : Fin n) : stretchedLatticeBox g (O p) = ambientColumnCollar room (arrayFootprint movie (placed p) scale) W := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · rw [hFoot]
      have hn := (hRealMargin p j).1
      have hw := Int.ofNat_lt.mpr (M.pos.trans_le hW)
      have hneq : (stretchedLatticeBox g (B p)).lower j ≠ room.lower j := by rw [hFoot] at hn; push_cast at hn; omega
      change g j ((B p).lower j - (M : ℤ)) = _
      simpa only [ambientColumnCollar, hneq, if_false] using (hGrow p j).2.1
    · rw [hFoot]
      have hn := (hRealMargin p j).2
      have hw := Int.ofNat_lt.mpr (M.pos.trans_le hW)
      have hneq : (stretchedLatticeBox g (B p)).upper j ≠ room.upper j := by rw [hFoot] at hn; push_cast at hn; omega
      change g j ((B p).upper j + (M : ℤ)) = _
      simpa only [ambientColumnCollar, hneq, if_false] using (hGrow p j).2.2
  have hWidePair : Pairwise fun p q => (arrayFootprint movie (placed p) scale).SeparatedBy
      (arrayFootprint movie (placed q) scale) ((2 * W + arrayGap : ℕ) : ℤ) := by
    have step (p q : Fin n) (hpq : p.val < q.val) : (arrayFootprint movie (placed p) scale).upper 0 +
        ((2 * W + arrayGap : ℕ) : ℤ) ≤ (arrayFootprint movie (placed q) scale).lower 0 := by
      have ho := hOrder p q hpq 0
      have hSep := hOrder' p q hpq 0
      have h := intervalLength_le_of_strictMono _ (hg 0) (show (O p).upper 0 ≤ (O q).lower 0 from hSep)
      change g 0 ((B q).lower 0 - (M : ℤ)) - g 0 ((B p).upper 0 + (M : ℤ)) ≥
        (B q).lower 0 - (M : ℤ) - ((B p).upper 0 + (M : ℤ)) at h
      rw [(hGrow q 0).2.1, (hGrow p 0).2.2] at h
      rw [hFoot p, hFoot q]
      change g 0 ((B p).upper 0) + _ ≤ g 0 ((B q).lower 0)
      change (B p).upper 0 + (earlyGap : ℤ) ≤ (B q).lower 0 at ho
      have he : (earlyGap : ℤ) = 2 * (M : ℤ) + clear + arrayGap + 1 := by dsimp only [earlyGap]; push_cast; ring
      have hc := Int.natCast_nonneg clear
      push_cast
      omega
    intro p q hpq
    rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h)) with h | h
    · exact ⟨0, Or.inl (step p q h)⟩
    · exact ⟨0, Or.inr (step q p h)⟩
  have hCell (v : Fin chart.count) : stretchedLatticeBox g (chart'.cell v) = chart.cell v := by
    apply HalfOpenLatticeBox.ext <;> funext j
    · change g j ((C j).compressed ((chart.cell v).lower j)) = (chart.cell v).lower j
      rw [hGedge j _ (hCutFree j _ (hCellLevel v j).1)]
      exact (C j).recovers _ (hCellCuts v j).1
    · change g j ((C j).compressed ((chart.cell v).upper j)) = (chart.cell v).upper j
      rw [hGedge j _ (hCutFree j _ (hCellLevel v j).2)]
      exact (C j).recovers _ (hCellCuts v j).2
  have hCore : stretchRegion g compressed = V := by
    dsimp only [compressed]
    rw [stretchRegion_biUnion]
    exact (Finset.biUnion_congr rfl
      (fun v _ => (stretchRegion_box g hg _).trans (congrArg HalfOpenLatticeBox.finsetCells (hCell v)))).trans chart.cover
  have hShell : stretchRegion g (compressed \ Finset.univ.biUnion (fun p => (O p).finsetCells)) =
      V \ Finset.univ.biUnion (fun p => (ambientColumnCollar room (arrayFootprint movie (placed p) scale) W).finsetCells) := by
    rw [stretchRegion_sdiff g hg, hCore, stretchRegion_biUnion]
    congr 1
    exact Finset.biUnion_congr rfl (fun p _ => (stretchRegion_box g hg _).trans (congrArg HalfOpenLatticeBox.finsetCells (hOuter p)))
  have hHPos : 0 < H.count := by
    let u := comp.lower
    have hu : u ∈ comp.finsetCells := (comp.mem_finsetCells_iff u).mpr (fun j => ⟨le_rfl, hRoomPos j⟩)
    have hu' : u ∈ compressed := hChart'.symm ▸ hCompSub hu
    have hOff : u ∉ Finset.univ.biUnion (fun p => (O p).finsetCells) := by
      intro h
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
      have hL := ((O p).mem_finsetCells_iff u).mp hp 0
      exact (not_le_of_gt (hStrictInset p 0).1) hL.1
    have hl : u ∈ compressed \ Finset.univ.biUnion (fun p => (O p).finsetCells) := Finset.mem_sdiff.mpr ⟨hu', hOff⟩
    rw [← H.cover] at hl
    obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp hl
    exact Nat.zero_lt_of_lt i.isLt
  obtain ⟨D, hDCount, hD⟩ := H.exists_capRoomStretch hWidth hHW g hg hGphase
  exact ⟨n, hn, placed, hHeight, hRealMargin, hWidePair, D.castRegion hShell, hDCount.symm ▸ hHPos, hD⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_countedCapRoom_four_p2mProof_848a9db1f18f := @ContinuousRectangleTilings.TwoAxisCondition.exists_countedCapRoom_four_p2mProof_848a9db1f18f
