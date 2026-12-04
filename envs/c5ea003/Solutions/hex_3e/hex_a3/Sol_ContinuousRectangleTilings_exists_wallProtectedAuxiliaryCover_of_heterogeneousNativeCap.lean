-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:54:36.574895+00:00
-- url     : https://prove2.me/submissions/2af66463-59ec-4a55-a604-92708d2a5e67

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
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_fa.hex_b9.Def_RectangleTilingsCutAtlasReadback
import Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_b2.hex_ea.Def_RectangleTilingsWallReserveCharts
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Theorems.hex_1e.hex_91.Thm_ContinuousRectangleTilings_EarlyWallReserve_heterogeneous_shortens_exactly
import Theorems.hex_ec.hex_47.Thm_ContinuousRectangleTilings_exists_uniformAuxiliaryCover_of_heterogeneousNativeCap

/-!
# Local upper cap patterns inside a periodic cohort core

Unchanged core boxes give upper primitives directly. A supplied
cap pattern need cover only the chosen core pieces together with the
physical terminals, with the selected array footprints removed.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

namespace AuxiliaryBasePrimitiveCover

variable {M width : ℕ} {U : Finset (Site 3)} {B : ℕ}



theorem box_subset (C : AuxiliaryBasePrimitiveCover M width B U) (t : Fin C.count) :
    (C.box t).finsetCells ⊆ U := by
  intro u hu
  have hm : u ∈ Finset.univ.biUnion (fun t => (C.box t).finsetCells) :=
    Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hu⟩
  exact C.cover ▸ hm









end AuxiliaryBasePrimitiveCover

namespace CohortCoreCover

variable {M width : ℕ} {U : Finset (Site 3)} (C : CohortCoreCover M width U)















end CohortCoreCover



end ContinuousRectangleTilings

end

/-! Exact region and receiving-plane readback in one auxiliary atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings





theorem stretchRegion_union (φ : Fin 3 → ℤ → ℤ) (U V : Finset (Site 3)) :
    stretchRegion φ (U ∪ V) = stretchRegion φ U ∪ stretchRegion φ V := by
  ext x
  change x ∈ (U ∪ V).biUnion _ ↔ x ∈ U.biUnion _ ∪ V.biUnion _
  simp only [Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨y, h, hp⟩ => h.elim (fun hu => Or.inl ⟨y, hu, hp⟩) (fun hv => Or.inr ⟨y, hv, hp⟩),
    fun h => h.elim (fun ⟨y, hu, hp⟩ => ⟨y, Or.inl hu, hp⟩) (fun ⟨y, hv, hp⟩ => ⟨y, Or.inr hv, hp⟩)⟩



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

/-! Concentrate available periodic stretch at the literal outer wall cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000

namespace ContinuousRectangleTilings

namespace WallGapStretch















end WallGapStretch

theorem stretchedBox_wallMargins_of_wallJumps {d : ℕ} (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ j, StrictMono (φ j)) (A R : HalfOpenLatticeBox d) (normal : Fin d) (buffer : ℕ)
    (hR : R.IsNestedIn A)
    (hl : φ normal (A.lower normal) + (buffer : ℤ) ≤ φ normal (A.lower normal + 1))
    (hu : φ normal (A.upper normal - 1) + (buffer : ℤ) ≤ φ normal (A.upper normal)) :
    (stretchedLatticeBox φ R).NormalWallMargins (stretchedLatticeBox φ A) normal buffer := by
  unfold HalfOpenLatticeBox.NormalWallMargins
  change (φ normal (R.lower normal) = φ normal (A.lower normal) ∨
      (buffer : ℤ) ≤ φ normal (R.lower normal) - φ normal (A.lower normal)) ∧
    (φ normal (R.upper normal) = φ normal (A.upper normal) ∨
      (buffer : ℤ) ≤ φ normal (A.upper normal) - φ normal (R.upper normal))
  constructor
  · by_cases he : R.lower normal = A.lower normal
    · exact Or.inl (congrArg (φ normal) he)
    · have h := (hR normal).1
      have ha := (hφ normal).monotone (show A.lower normal + 1 ≤ R.lower normal by omega)
      exact Or.inr (by omega)
  · by_cases he : R.upper normal = A.upper normal
    · exact Or.inl (congrArg (φ normal) he)
    · have h := (hR normal).2.2
      have ha := (hφ normal).monotone (show R.upper normal ≤ A.upper normal - 1 by omega)
      exact Or.inr (by omega)

end ContinuousRectangleTilings

/-! A positive compressed auxiliary cover inherits the real outer-wall guards on stretching. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

theorem exists_stretch_with_wallMargins {M transverse bound : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (hWide : 0 < transverse)
    (A : HalfOpenLatticeBox 3) (hU : U ⊆ A.finsetCells) (φ : Fin 3 → ℤ → ℤ)
    (hφ : ∀ j, StrictMono (φ j)) (hPhase : ∀ j u, φ j u ≡ u [ZMOD (M : ℤ)]) (buffer : ℕ)
    (hl : ∀ j, φ j (A.lower j) + (buffer : ℤ) ≤ φ j (A.lower j + 1))
    (hu : ∀ j, φ j (A.upper j - 1) + (buffer : ℤ) ≤ φ j (A.upper j)) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse bound (stretchRegion φ U),
      ∀ p, (D.box p).NormalWallMargins (stretchedLatticeBox φ A) (D.normal p) buffer ∧
        (D.box p).NormalContactWidth (stretchedLatticeBox φ A) (D.normal p) buffer := by
  classical
  let B (p : Fin C.count) := stretchedLatticeBox φ (C.box p)
  have hPositive (p : Fin C.count) (j : Fin 3) : (C.box p).lower j < (C.box p).upper j := by
    by_cases hj : j = C.normal p
    · subst j
      exact (C.geometry p).supportPositive
    · exact sub_pos.mp ((Int.natCast_pos.mpr hWide).trans_le ((C.geometry p).transverseFat j hj))
  have hPrim (p : Fin C.count) : AuxiliaryPeriodicPrimitive M transverse (B p) (C.normal p) := by
    refine ⟨(hφ _ ((C.geometry p).supportPositive)), ?_, ?_⟩
    · let j := C.normal p
      have h := (hPhase j ((C.box p).upper j)).sub (hPhase j ((C.box p).lower j))
      exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (C.geometry p).supportPeriod))
    · intro j hj
      exact ((C.geometry p).transverseFat j hj).trans (intervalLength_le_of_strictMono _ (hφ j) (hPositive p j).le)
  have hDisjoint : Pairwise fun p q => Disjoint (B p).finsetCells (B q).finsetCells := by
    intro p q hpq
    change Disjoint (stretchedLatticeBox φ (C.box p)).finsetCells (stretchedLatticeBox φ (C.box q)).finsetCells
    rw [← stretchRegion_box φ hφ, ← stretchRegion_box φ hφ]
    exact wireGridLiftCells_disjoint φ hφ (C.disjoint hpq)
  have hCover : Finset.univ.biUnion (fun p => (B p).finsetCells) = stretchRegion φ U := by
    calc
      _ = Finset.univ.biUnion (fun p => stretchRegion φ (C.box p).finsetCells) :=
        Finset.biUnion_congr rfl fun p _ => (stretchRegion_box φ hφ (C.box p)).symm
      _ = stretchRegion φ (Finset.univ.biUnion fun p => (C.box p).finsetCells) := (stretchRegion_biUnion φ _ _).symm
      _ = _ := congrArg (stretchRegion φ) C.cover
  let D : AuxiliaryBasePrimitiveCover M transverse bound (stretchRegion φ U) :=
    ⟨C.count, C.count_le, B, C.normal, hPrim, hDisjoint, hCover⟩
  refine ⟨D, fun p => ?_⟩
  have hNested : (C.box p).IsNestedIn A := fun j => by
    obtain ⟨hL, hU⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset (hPositive p) ((C.box_subset p).trans hU) j
    exact ⟨hL, (hPositive p j).le, hU⟩
  refine ⟨stretchedBox_wallMargins_of_wallJumps φ hφ A (C.box p) (C.normal p) buffer hNested (hl _) (hu _), ?_⟩
  intro hContact
  let j := C.normal p
  have hpos : (C.box p).lower j < (C.box p).upper j := hPositive p j
  change φ j ((C.box p).lower j) = φ j (A.lower j) ∨ φ j ((C.box p).upper j) = φ j (A.upper j) at hContact
  change (buffer : ℤ) ≤ φ j ((C.box p).upper j) - φ j ((C.box p).lower j)
  rcases hContact with h | h
  · have he := (hφ j).injective h
    have hUp := (hφ j).monotone (show A.lower j + 1 ≤ (C.box p).upper j by omega)
    have hJump := hl j
    rw [h]
    omega
  · have he := (hφ j).injective h
    have hLo := (hφ j).monotone (show (C.box p).lower j ≤ A.upper j - 1 by omega)
    have hJump := hu j
    rw [h]
    omega

end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

end

/-! A finite cut atlas built directly from all literal pieces of the cap. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Include every endpoint of the regular cells, native path and input
cells, their two interface boxes, and the actual array holes. The
number of levels depends only on the number of pieces. -/
theorem exists_heterogeneousCapCuts {κ τ : Type} [Fintype κ] [Fintype τ]
    {nativeFat regularFat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart regularFat region) {input path : κ → Finset (Site 3)}
    (C : ∀ i, ExteriorFatChart nativeFat (path i)) (first : ∀ i, Fin (C i).count)
    (F : ∀ i, CohortInputBoxChart nativeFat (input i) ((C i).cell (first i)))
    (R S : κ → HalfOpenLatticeBox 3) (oldCount : τ → ℕ)
    (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3)
    (N arrayCount : ℕ) (hA : A.count ≤ N) (hC : ∀ i, (C i).count ≤ 7)
    (hOld : ∀ t, oldCount t ≤ arrayCount) :
    ∃ levels : Fin 3 → Finset ℤ,
      (∀ j, (levels j).card ≤ 2 * (N + 11 * Fintype.card κ + Fintype.card τ * arrayCount)) ∧
      (∀ v, UsesCuts levels (A.cell v)) ∧
      (∀ i v, UsesCuts levels ((C i).cell v)) ∧
      (∀ i v, UsesCuts levels ((F i).box v)) ∧
      (∀ i, UsesCuts levels (R i) ∧ UsesCuts levels (S i)) ∧
      ∀ t p, UsesCuts levels (old t p) := by
  classical
  let Base := Fin A.count
  let Path := Σ i, Fin (C i).count
  let Input := Σ i, Fin (F i).count
  let Old := Σ t, Fin (oldCount t)
  let Piece := Base ⊕ (Path ⊕ (Input ⊕ (κ ⊕ (κ ⊕ Old))))
  let box : Piece → HalfOpenLatticeBox 3 :=
    Sum.elim A.cell (Sum.elim (fun p : Path => (C p.1).cell p.2)
      (Sum.elim (fun p : Input => (F p.1).box p.2) (Sum.elim R (Sum.elim S (fun p : Old => old p.1 p.2)))))
  let levels (j : Fin 3) := (Finset.univ : Finset Piece).biUnion fun p => {(box p).lower j, (box p).upper j}
  have hUses (p : Piece) : UsesCuts levels (box p) := by
    intro j
    constructor <;> exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by simp⟩
  have hPath : Fintype.card Path ≤ Fintype.card κ * 7 := by
    change Fintype.card (Σ i, Fin (C i).count) ≤ _
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset κ)) (fun i _ => hC i))
  have hInput : Fintype.card Input ≤ Fintype.card κ * 2 := by
    change Fintype.card (Σ i, Fin (F i).count) ≤ _
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset κ)) (fun i _ => (F i).count_le))
  have hOldCard : Fintype.card Old ≤ Fintype.card τ * arrayCount := by
    change Fintype.card (Σ t, Fin (oldCount t)) ≤ _
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset τ)) (fun t _ => hOld t))
  have hPieces : Fintype.card Piece ≤ N + 11 * Fintype.card κ + Fintype.card τ * arrayCount := by
    simp only [Piece, Fintype.card_sum, Base, Fintype.card_fin]
    omega
  refine ⟨levels, ?_, fun v => hUses (.inl v), fun i v => hUses (.inr (.inl ⟨i, v⟩)),
    fun i v => hUses (.inr (.inr (.inl ⟨i, v⟩))), fun i =>
      ⟨hUses (.inr (.inr (.inr (.inl i)))), hUses (.inr (.inr (.inr (.inr (.inl i)))))⟩,
    fun t p => hUses (.inr (.inr (.inr (.inr (.inr ⟨t, p⟩)))))⟩
  intro j
  calc
    _ ≤ ∑ p : Piece, ({(box p).lower j, (box p).upper j} : Finset ℤ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Piece, 2 := Finset.sum_le_sum (fun p _ => Finset.card_insert_le _ _)
    _ = 2 * Fintype.card Piece := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hPieces

end ContinuousRectangleTilings

end

/-! Reserve fixed period-wide wall strips before compressing the later interior chart. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

namespace EarlyWallReserve









theorem restore_phase {lo hi reserve period : ℤ} (h : period ∣ reserve) (x : ℤ) :
    restore lo hi reserve x ≡ x [ZMOD period] := by
  have hR := Int.modEq_zero_iff_dvd.mpr h
  have hTwo := hR.add hR
  unfold restore
  split_ifs
  · rfl
  · simpa only [zero_add, add_zero, mul_zero, ← two_mul] using (Int.ModEq.refl x).add hTwo
  · simpa only [add_zero] using (Int.ModEq.refl x).add hR









end EarlyWallReserve

end ContinuousRectangleTilings

end

/-! Transport an actual physical chart into the region before wall reserves are restored. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.EarlyWallReserve







theorem shortenBox_isNestedIn {d : ℕ} {A B C : HalfOpenLatticeBox d} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (hC : EligibleBox A C reserve) (h : B.IsNestedIn C) :
    (shortenBox A reserve B).IsNestedIn (shortenBox A reserve C) :=
  fun j => ⟨(shorten_le_iff hReserve (hRoom j) (hC j).1 (hB j).1).mpr (h j).1,
    (shorten_le_iff hReserve (hRoom j) (hB j).1 (hB j).2).mpr (h j).2.1,
    (shorten_le_iff hReserve (hRoom j) (hB j).2 (hC j).2).mpr (h j).2.2⟩











end ContinuousRectangleTilings.EarlyWallReserve

end

/-! Restore the physical positive H-cover from its actual reduced cap chart. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.EarlyWallReserve



theorem stretch_shortenBoxes {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    {A : HalfOpenLatticeBox 3} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : ∀ t ∈ I, EligibleBox A (B t) reserve) :
    stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve)
      (I.biUnion fun t => (shortenBox A reserve (B t)).finsetCells) = I.biUnion (fun t => (B t).finsetCells) := by
  rw [stretchRegion_biUnion]
  apply Finset.biUnion_congr rfl
  intro t ht
  rw [stretchRegion_box _ (fun _ => restore_strictMono hReserve), restore_shortenBox hReserve hRoom (hB t ht)]



/-- The real wall reserve survives any further compression or solving
inside the shortened ambient. Restore the physical H cover at the end. -/
theorem exists_restoredAuxiliaryCover {M transverse bound : ℕ} {V U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound V) (hWide : 0 < transverse)
    (A : HalfOpenLatticeBox 3) (reserve : ℕ)
    (hDvd : (M : ℤ) ∣ (reserve : ℤ)) (hRoom : ∀ j, A.lower j + 2 * (reserve : ℤ) < A.upper j)
    (hSub : V ⊆ (shortenBox A reserve A).finsetCells)
    (hRead : stretchRegion (fun j => restore (A.lower j) (A.upper j) reserve) V = U) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse bound U,
      ∀ p, (D.box p).NormalWallMargins A (D.normal p) reserve ∧
        (D.box p).NormalContactWidth A (D.normal p) reserve := by
  let B := shortenBox A reserve A
  let φ (j : Fin 3) := restore (A.lower j) (A.upper j) reserve
  have hr := Int.natCast_nonneg reserve
  have hB : stretchedLatticeBox φ B = A :=
    restore_shortenBox hr hRoom (fun _ => ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)
  have hLo (j : Fin 3) : φ j (B.lower j) + reserve ≤ φ j (B.lower j + 1) := by
    have he : B.lower j = A.lower j := by
      change shorten (A.lower j) (A.upper j) reserve (A.lower j) = A.lower j
      simp [shorten]
    change restore _ _ _ (B.lower j) + reserve ≤ restore _ _ _ (B.lower j + 1)
    rw [he]
    unfold restore
    split_ifs <;> omega
  have hHi (j : Fin 3) : φ j (B.upper j - 1) + reserve ≤ φ j (B.upper j) := by
    have he : B.upper j = A.upper j - 2 * (reserve : ℤ) := by
      change shorten (A.lower j) (A.upper j) reserve (A.upper j) = _
      have h := hRoom j
      simp [shorten, show ¬A.upper j ≤ A.lower j by omega]
    have h := hRoom j
    change restore _ _ _ (B.upper j - 1) + reserve ≤ restore _ _ _ (B.upper j)
    rw [he]
    unfold restore
    split_ifs <;> omega
  obtain ⟨D, hD⟩ := C.exists_stretch_with_wallMargins hWide B hSub φ
    (fun _ => restore_strictMono hr) (fun _ _ => restore_phase hDvd _) reserve hLo hHi
  rw [hB] at hD
  exact ⟨D.castRegion hRead, hD⟩

end ContinuousRectangleTilings.EarlyWallReserve

end

/-! Exact physical cap region and charge under the early wall reserves. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings.EarlyWallReserve

theorem shortenBox_pos {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (j : Fin d) (h : B.lower j < B.upper j) :
    (shortenBox A reserve B).lower j < (shortenBox A reserve B).upper j := by
  exact lt_of_not_ge (fun he => h.not_ge ((shorten_le_iff hReserve (hRoom j) (hB j).2 (hB j).1).mp he))

theorem shortenBox_width_of_surplus {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve need : ℤ}
    (hReserve : 0 ≤ reserve) (hNeed : 0 < need) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (j : Fin d) (h : need + 2 * reserve ≤ B.upper j - B.lower j) :
    need ≤ (shortenBox A reserve B).upper j - (shortenBox A reserve B).lower j :=
  shortenBox_width hRoom hReserve hB j (by omega) (by split_ifs <;> omega)

theorem shortenBox_separated {d : ℕ} {A B C : HalfOpenLatticeBox d} {reserve gap : ℤ}
    (hReserve : 0 ≤ reserve) (hGap : 0 < gap) (hRoom : ∀ j, A.lower j + 2 * reserve < A.upper j)
    (hB : EligibleBox A B reserve) (hC : EligibleBox A C reserve) (h : B.SeparatedBy C (gap + 2 * reserve)) :
    (shortenBox A reserve B).SeparatedBy (shortenBox A reserve C) gap := by
  obtain ⟨j, h | h⟩ := h
  · refine ⟨j, Or.inl ?_⟩
    have he := shorten_width_of_boundarySurplus (hRoom j) hReserve (hB j).2 (hC j).1 (need := gap)
      (by omega) (by split_ifs <;> omega)
    change shorten (A.lower j) (A.upper j) reserve (B.upper j) + gap ≤
      shorten (A.lower j) (A.upper j) reserve (C.lower j)
    omega
  · refine ⟨j, Or.inr ?_⟩
    have he := shorten_width_of_boundarySurplus (hRoom j) hReserve (hC j).2 (hB j).1 (need := gap)
      (by omega) (by split_ifs <;> omega)
    change shorten (A.lower j) (A.upper j) reserve (C.upper j) + gap ≤
      shorten (A.lower j) (A.upper j) reserve (B.lower j)
    omega

theorem shortened_box_width_interior {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve : ℤ}
    (hReserve : 0 ≤ reserve) (j : Fin d)
    (hL : A.lower j + reserve < B.lower j ∧ B.lower j < A.upper j - reserve)
    (hU : A.lower j + reserve < B.upper j ∧ B.upper j < A.upper j - reserve) :
    (shortenBox A reserve B).upper j - (shortenBox A reserve B).lower j = B.upper j - B.lower j :=
  shortened_gap_interior hReserve hL hU

theorem eligibleBox_of_interiorCuts {d : ℕ} {A B : HalfOpenLatticeBox d} {reserve : ℤ}
    (h : ∀ j, (A.lower j + reserve < B.lower j ∧ B.lower j < A.upper j - reserve) ∧
      (A.lower j + reserve < B.upper j ∧ B.upper j < A.upper j - reserve)) : EligibleBox A B reserve :=
  fun j => ⟨Or.inr (Or.inr (h j).1), Or.inr (Or.inr (h j).2)⟩



end ContinuousRectangleTilings.EarlyWallReserve

end

/-! Apply the actual positive auxiliary solver after taking out an early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve

/-- The reserve is fixed before the native thresholds and the later counts.
The physical charts keep all terminal cuts and explicitly supply the
surplus needed for the few distances shortened at the two walls. -/
theorem exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap_p2mProof_7a8097f2e486
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d)
    (hcd : Nat.Coprime c d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount arrayBound nativeCount arrayGroups : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ (A : HalfOpenLatticeBox 3) {region : Finset (Site 3)}
        (G : ExteriorFatChart ((regularFat : ℤ) + 2 * (reserve : ℤ)) region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (input path : κ → Finset (Site 3))
        (C : ∀ i, ExteriorFatChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (path i))
        (first last : ∀ i, Fin (C i).count)
        (F : ∀ i, CohortInputBoxChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (side : κ → Bool)
        (mark : κ ⊕ τ → Fin G.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      (∀ j, A.lower j + 2 * (reserve : ℤ) < A.upper j) →
      Function.Injective mark → G.count ≤ N → Fintype.card κ ≤ nativeCount → Fintype.card τ ≤ arrayGroups →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, let B := G.cell (mark (.inl i))
        (depth : ℤ) + 2 * (reserve : ℤ) ≤ B.upper (axis i) - B.lower (axis i)) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, B.lower j ≤ (S i).lower j ∧ (S i).upper j ≤ B.upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        if side i then B.upper (axis i) = (R i).lower (axis i)
        else B.lower (axis i) = (R i).upper (axis i)) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p j, let B := G.cell (mark (.inr t))
        (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ (old t p).lower j - B.lower j ∧
        (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ B.upper j - (old t p).upper j) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) ((regularClear : ℤ) + 2 * (reserve : ℤ))) →
      (∀ v, EligibleBox A (G.cell v) reserve) →
      (∀ i v, EligibleBox A ((C i).cell v) reserve) →
      (∀ i v, EligibleBox A ((F i).box v) reserve) →
      (∀ i, EligibleBox A (R i) reserve ∧ EligibleBox A (S i) reserve) →
      (∀ t p j, (A.lower j + (reserve : ℤ) < (old t p).lower j ∧ (old t p).lower j < A.upper j - (reserve : ℤ)) ∧
        (A.lower j + (reserve : ℤ) < (old t p).upper j ∧ (old t p).upper j < A.upper j - (reserve : ℤ))) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let active := (region \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)
      active ⊆ A.finsetCells → finiteRegionCharge (auxiliaryBarPalette M c d) active = 0 →
      ∃ W : AuxiliaryBasePrimitiveCover M width bound active,
        ∀ p, (W.box p).NormalWallMargins A (W.normal p) reserve ∧
          (W.box p).NormalContactWidth A (W.normal p) reserve := by
  classical
  obtain ⟨D, hD, solve⟩ := exists_uniformAuxiliaryCover_of_heterogeneousNativeCap M c d width hc hd hcd
  refine ⟨D, hD, fun period hPeriod hM hDep reserve hrDvd => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hPeriod hM hDep
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hNat, hNClear, solve⟩ := solve a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hNat, hNClear, fun N arrayCount arrayBound nativeCount arrayGroups => ?_⟩
  obtain ⟨regularFat, regularClear, hReg, hRClear, solve⟩ := solve N arrayCount arrayBound
  refine ⟨regularFat, regularClear, hReg, hRClear, fun gap depth hGN hGR hD => ?_⟩
  let count := 2 * (N + 11 * nativeCount + arrayGroups * arrayCount)
  obtain ⟨bound, solve⟩ := solve gap depth hGN hGR hD count
  refine ⟨bound, ?_⟩
  intro A region G κ τ _ _ input path C first last F R S axis side mark oldCount old hRoom
    hMark hN hNK hNT hCount hDis hPair hFit hOmit hPos hNest hFace hSDep hSPan hGDep hTangent hCover hShared
    hArrayCount hSize hGap hSep hGCut hCCut hFCut hRSCut hOldInset arrays active hActive hZero
  let r := (reserve : ℤ)
  have hr : 0 ≤ r := Int.natCast_nonneg reserve
  have hnf := Int.natCast_pos.mpr hNat
  have hrf := Int.natCast_pos.mpr hReg
  have hrc := Int.natCast_pos.mpr hRClear
  let φ (j : Fin 3) := restore (A.lower j) (A.upper j) r
  have hm (j : Fin 3) : StrictMono (φ j) := restore_strictMono hr
  let cut := shortenBox A r
  let base := Finset.univ.biUnion fun v => (cut (G.cell v)).finsetCells
  let inp (i : κ) := Finset.univ.biUnion fun v => (cut ((F i).box v)).finsetCells
  let run (i : κ) := Finset.univ.biUnion fun v => (cut ((C i).cell v)).finsetCells
  let G' : ExteriorFatChart regularFat base := shortenExteriorChart G hrf hr hRoom hGCut
  let C' (i : κ) : ExteriorFatChart nativeFat (run i) := shortenExteriorChart (C i) hnf hr hRoom (hCCut i)
  let F' (i : κ) : CohortInputBoxChart nativeFat (inp i) ((C' i).cell (first i)) :=
    shortenCohortInput (F i) hnf hr hRoom (hFCut i) (hCCut i (first i))
  let old' (t : τ) (p : Fin (oldCount t)) := cut (old t p)
  have hOldCut (t : τ) (p : Fin (oldCount t)) := eligibleBox_of_interiorCuts (hOldInset t p)
  have hOldOrd (t : τ) (p : Fin (oldCount t)) (j : Fin 3) : (old t p).lower j ≤ (old t p).upper j := by
    have hs := (hSize t p j).1
    have hs' := Int.natCast_nonneg minimum
    omega
  have hOldNest (t : τ) (p : Fin (oldCount t)) : (old t p).IsNestedIn (G.cell (mark (.inr t))) := by
    intro j
    have h := hGap t p j
    exact ⟨by omega, hOldOrd t p j, by omega⟩
  have hOldPair : Pairwise fun p q : Σ t, Fin (oldCount t) =>
      Disjoint (old p.1 p.2).finsetCells (old q.1 q.2).finsetCells := by
    rintro ⟨t, p⟩ ⟨u, q⟩ hn
    by_cases he : t = u
    · subst u
      exact (hSep t (fun he => hn (by cases he; rfl))).disjoint_finsetCells (by omega)
    · have hn' : mark (.inr t) ≠ mark (.inr u) := hMark.ne (fun he' => he (Sum.inr.inj he'))
      exact Finset.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (G.disjoint hn')
        (((G.cell (mark (.inr t))).mem_finsetCells_iff x).mp ((hOldNest t p).finsetCells_subset hx))
        (((G.cell (mark (.inr u))).mem_finsetCells_iff x).mp ((hOldNest u q).finsetCells_subset hy))
  let holes := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old' t p).finsetCells
  let small := (base \ holes) ∪ Finset.univ.biUnion (fun i => inp i ∪ run i)
  have hLedger : stretchRegion φ small = active ∧
      finiteRegionCharge (auxiliaryBarPalette M c d) small = finiteRegionCharge (auxiliaryBarPalette M c d) active :=
    heterogeneous_shortens_exactly (auxiliaryBarPalette_twoAxisCondition M c d hcd) period hPeriod A r hr hrDvd hRoom
      G input path C first F oldCount old (by omega) (by omega) hGCut hCCut hFCut hOldCut hOldOrd hOldPair
      (fun t p => (hOldNest t p).finsetCells_subset.trans (G.cell_subset _)) hDis hPair
      (fun i => (hOmit i).mono_right (hFit i))
  have hBase : stretchRegion φ base = region :=
    (stretch_shortenBoxes Finset.univ G.cell hr hRoom (fun v _ => hGCut v)).trans G.cover
  have hInp (i : κ) : stretchRegion φ (inp i) = input i :=
    (stretch_shortenBoxes Finset.univ (F i).box hr hRoom (fun v _ => hFCut i v)).trans (F i).union_eq
  have hRun (i : κ) : stretchRegion φ (run i) = path i :=
    (stretch_shortenBoxes Finset.univ (C i).cell hr hRoom (fun v _ => hCCut i v)).trans (C i).cover
  have hBranch (i : κ) : stretchRegion φ (inp i ∪ run i) = input i ∪ path i := by
    rw [stretchRegion_union, hInp, hRun]
  have hR (i : κ) : stretchRegion φ (cut (R i)).finsetCells = (R i).finsetCells := by
    rw [stretchRegion_box φ hm, restore_shortenBox hr hRoom (hRSCut i).1]
  have hNewDis (i : κ) : Disjoint (inp i) (run i) := by
    apply (stretchRegion_disjoint_iff φ hm _ _).mp
    rw [hInp, hRun]
    exact hDis i
  have hNewPair : Pairwise fun i j => Disjoint (inp i ∪ run i) (inp j ∪ run j) := by
    intro i j hn
    apply (stretchRegion_disjoint_iff φ hm _ _).mp
    rw [hBranch, hBranch]
    exact hPair hn
  have hNewFit (i : κ) : inp i ∪ run i ⊆ (cut (R i)).finsetCells := by
    apply (stretchRegion_subset_iff φ hm _ _).mp
    rw [hBranch, hR]
    exact hFit i
  have hNewOmit (i : κ) : Disjoint base (cut (R i)).finsetCells := by
    apply (stretchRegion_disjoint_iff φ hm _ _).mp
    rw [hBase, hR]
    exact hOmit i
  let short (j : Fin 3) := shorten (A.lower j) (A.upper j) r
  have hDepthPos : (0 : ℤ) < depth := by
    have h := Nat.mul_pos (hMin.trans_le ha) period.pos
    exact Int.natCast_pos.mpr (by omega)
  have hSPos : (0 : ℤ) < ((a * period + gap : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (by have h := Nat.mul_pos (hMin.trans_le ha) period.pos; omega)
  have hTWidth (i : κ) (j : Fin 3) (hj : j ≠ axis i) :
      2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) + ((K * (a * period + period + gap) : ℕ) : ℤ)
        ≤ (cut (S i)).upper j - (cut (S i)).lower j := by
    have h₀ := Int.natCast_nonneg gap
    have h₁ := Int.natCast_nonneg (K * (a * period + period + gap))
    exact shortenBox_width_of_surplus hr (by omega) hRoom (hRSCut i).2 j (hSPan i j hj)
  have hNewGap (t : τ) (p : Fin (oldCount t)) (j : Fin 3) :
      (regularClear : ℤ) ≤ (old' t p).lower j - (G'.cell (mark (.inr t))).lower j ∧
      (regularClear : ℤ) ≤ (G'.cell (mark (.inr t))).upper j - (old' t p).upper j := by
    have h := hGap t p j
    exact ⟨shorten_width_of_boundarySurplus (hRoom j) hr (hGCut _ j).1 (hOldCut t p j).1
        (by omega) (by split_ifs <;> omega),
      shorten_width_of_boundarySurplus (hRoom j) hr (hOldCut t p j).2 (hGCut _ j).2
        (by omega) (by split_ifs <;> omega)⟩
  obtain ⟨levels, hLevels, hACuts, hCCuts, hFCuts, hRCuts, hOldCuts⟩ :=
    exists_heterogeneousCapCuts G' C' first F' (cut ∘ R) (cut ∘ S) oldCount old' N arrayCount hN hCount hArrayCount
  have hCutCount (j : Fin 3) : (levels j).card ≤ count :=
    (hLevels j).trans (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hNK) N) (Nat.mul_le_mul_right _ hNT)))
  obtain ⟨W⟩ :=
    solve G' inp run C' first last F' (cut ∘ R) (cut ∘ S) axis side mark oldCount old' hMark hN hCount
      hNewDis hNewPair hNewFit hNewOmit (fun i j => shortenBox_pos hr hRoom (hRSCut i).1 j (hPos i j))
      (fun i => ⟨shortenBox_isNestedIn hr hRoom (hCCut i (last i)) (hRSCut i).1 (hNest i).1,
        shortenBox_isNestedIn hr hRoom (hRSCut i).2 (hCCut i (last i)) (hNest i).2⟩)
      (fun i => by
        have h := hFace i
        cases hs : side i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
          exact congrArg (short (axis i)) h)
      (fun i => shortenBox_width_of_surplus hr hSPos hRoom (hRSCut i).2 (axis i) (hSDep i))
      hTWidth
      (fun i => shortenBox_width_of_surplus hr hDepthPos hRoom (hGCut _) (axis i) (hGDep i))
      (fun i j hj => ⟨(shorten_le_iff hr (hRoom j) (hGCut _ j).1 (hRSCut i |>.2 j).1).mpr (hTangent i j hj).1,
        (shorten_le_iff hr (hRoom j) (hRSCut i |>.2 j).2 (hGCut _ j).2).mpr (hTangent i j hj).2⟩)
      (fun i j hj => ⟨(shorten_le_iff hr (hRoom j) (hRSCut i |>.1 j).1 (hGCut _ j).1).mpr (hCover i j hj).1,
        (shorten_le_iff hr (hRoom j) (hGCut _ j).2 (hRSCut i |>.1 j).2).mpr (hCover i j hj).2⟩)
      (fun i => by
        have h := hShared i
        cases hs : side i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
          exact congrArg (short (axis i)) h)
      hArrayCount
      (fun t p => shortenBox_isNestedIn hr hRoom (hOldCut t p) (hGCut _) (hOldNest t p))
      (fun t p j => by
        change (minimum : ℤ) ≤ (cut (old t p)).upper j - (cut (old t p)).lower j ∧ _
        rw [shortened_box_width_interior hr j (hOldInset t p j).1 (hOldInset t p j).2]
        exact hSize t p j)
      (fun t p j => ⟨Or.inr (hNewGap t p j).1, Or.inr (hNewGap t p j).2⟩)
      (fun t p q hn => shortenBox_separated hr hrc hRoom (hOldCut t p) (hOldCut t q) (hSep t hn))
      levels hCutCount hACuts hCCuts hFCuts hRCuts hOldCuts (hLedger.2.trans hZero)
  have hAShort : stretchedLatticeBox φ (cut A) = A :=
    restore_shortenBox hr hRoom (fun _ => ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)
  have hShort : small ⊆ (cut A).finsetCells := by
    apply (stretchRegion_subset_iff φ hm _ _).mp
    rw [hLedger.1, stretchRegion_box φ hm, hAShort]
    exact hActive
  have hrM : (M : ℤ) ∣ r := by
    exact (Int.natCast_dvd_natCast.mpr hM).trans hrDvd
  exact exists_restoredAuxiliaryCover W hWide A reserve hrM hRoom hShort hLedger.1

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap_p2mProof_7a8097f2e486 := @ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap_p2mProof_7a8097f2e486
