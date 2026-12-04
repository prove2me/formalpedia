-- Prove2me | Definitions.hex_f3.hex_e1.Def_RectangleTilingsWideFiniteCutCompression
-- name    : RectangleTilingsWideFiniteCutCompression
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:37:21.694421+00:00
-- url     : https://prove2.me/theorems/f3e14cc3-8815-56a5-bddf-2a501f983c72
-- title:
--   RectangleTilingsWideFiniteCutCompression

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
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_60.hex_e0.Def_RectangleTilingsPrivateWires
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Compress distant cuts into a bounded residue-correct template. The
return stretch can expand every unit interval, preserving the template
size and the literal protected cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 9000000
noncomputable section

namespace ContinuousRectangleTilings

structure WideFiniteCutCompression (S : Finset ℤ) (M : ℕ+) (keep : ℕ) (stride : ℤ) where
  compressed : ℤ → ℤ
  stretch : ℤ → ℤ
  expands : ∀ x y : ℤ, x ≤ y → stride * (y - x) ≤ stretch y - stretch x
  phase : ∀ u : ℤ, stretch u ≡ u [ZMOD (M : ℤ)]
  recovers : ∀ t ∈ S, stretch (compressed t) = t
  bounded : ∀ t ∈ S, 0 ≤ compressed t ∧ compressed t ≤ (M : ℤ) + S.card * (keep + (M : ℤ))
  cutGap : ∀ x ∈ S, ∀ y ∈ S, x < y → (keep : ℤ) ≤ compressed y - compressed x
  upperTail : ∀ x ∈ S, (∀ y ∈ S, y ≤ x) → ∀ u ≥ compressed x, stretch u = x + stride * (u - compressed x)

namespace WideFiniteCutCompression

theorem mono {S : Finset ℤ} {M : ℕ+} {keep : ℕ} {stride : ℤ}
    (C : WideFiniteCutCompression S M keep stride) (h : 1 ≤ stride) : StrictMono C.stretch := by
  intro x y hxy
  have hx := C.expands x y hxy.le
  have hy : 0 < stride * (y - x) := mul_pos (by omega) (sub_pos.mpr hxy)
  omega

theorem admissible {S : Finset ℤ} {M : ℕ+} {keep : ℕ} {stride : ℤ}
    (C : WideFiniteCutCompression S M keep stride) : AdmissibleChargeMesh (M : ℕ) C.stretch := by
  intro x
  have h := (C.phase (x + 1)).sub (C.phase x)
  simpa only [add_sub_cancel_left] using h

/-- Recover the existing exact-cut chart interface by extending past the
last retained cut with the unit-slope tail it expects. -/
theorem as_finiteCutCompression {S : Finset ℤ} {M : ℕ+} {keep : ℕ} {stride : ℤ}
    (C : WideFiniteCutCompression S M keep stride) (hKeep : 0 < keep) (hStride : 1 ≤ stride)
    (hS : S.Nonempty) :
    ∃ D : FiniteCutCompression S M keep, D.compressed = C.compressed ∧
      ∀ u ≤ C.compressed (S.max' hS), D.stretch u = C.stretch u := by
  classical
  let top := S.max' hS
  let k := C.compressed top
  have ht : top ∈ S := Finset.max'_mem _ _
  have hLast (x : ℤ) (hx : x ∈ S) : x ≤ top := Finset.le_max' _ _ hx
  have hk (x : ℤ) (hx : x ∈ S) : C.compressed x ≤ k := by
    rcases (hLast x hx).eq_or_lt with h | h
    · exact h ▸ le_rfl
    · have hu := C.cutGap x hx top ht h
      change (keep : ℤ) ≤ k - C.compressed x at hu
      omega
  let f (u : ℤ) := if k < u then top + (u - k) else C.stretch u
  have hEq (u : ℤ) (hu : u ≤ k) : f u = C.stretch u := if_neg (not_lt_of_ge hu)
  have hK : C.stretch k = top := C.recovers top ht
  have hPos : (0 : ℤ) < keep := Int.ofNat_lt.mpr hKeep
  refine ⟨⟨C.compressed, f, ?_, ?_, fun t ht' => (hEq _ (hk t ht')).trans (C.recovers t ht'), C.bounded,
    ?_, ?_⟩, rfl, hEq⟩
  · intro x y hxy
    by_cases hy : y ≤ k
    · rw [hEq x (hxy.le.trans hy), hEq y hy]
      exact C.mono hStride hxy
    · rw [show f y = top + (y - k) from if_pos (lt_of_not_ge hy)]
      by_cases hx : x ≤ k
      · rw [hEq x hx]
        have hl := (C.mono hStride).monotone hx
        rw [hK] at hl
        omega
      · rw [show f x = top + (x - k) from if_pos (lt_of_not_ge hx)]
        omega
  · intro u
    by_cases hu : u ≤ k
    · rw [hEq u hu]
      exact C.phase u
    · rw [show f u = top + (u - k) from if_pos (lt_of_not_ge hu)]
      have h := C.phase k
      rw [hK] at h
      convert h.add (Int.ModEq.refl (u - k)) using 1 <;> ring
  · intro x hx y hy hxy
    rcases hxy.eq_or_lt with h | h
    · subst y
      simp [hPos.le]
    · have hGap := C.cutGap x hx y hy h
      have hOrd : C.compressed x ≤ C.compressed y := by omega
      have hExp := C.expands _ _ hOrd
      rw [C.recovers x hx, C.recovers y hy] at hExp
      have hScale := mul_le_mul_of_nonneg_right hStride (sub_nonneg.mpr hOrd)
      rw [one_mul] at hScale
      exact ⟨(min_le_left _ _).trans hGap, hScale.trans hExp⟩
  · intro x hx hMax u hu
    have he : x = top := le_antisymm (hLast x hx) (hMax top ht)
    subst x
    change k ≤ u at hu
    rcases hu.eq_or_lt with h | h
    · subst u
      rw [hEq _ le_rfl, hK]
      dsimp only [k]
      ring
    · rw [show f u = top + (u - k) from if_pos h]
      dsimp only [k]
      ring

end WideFiniteCutCompression

theorem exists_wideFiniteCutCompression (S : Finset ℤ) (M : ℕ+) (keep : ℕ) (stride : ℤ)
    (hKeep : 0 < keep) (hStride : 1 ≤ stride) (hStrideM : (M : ℤ) ∣ stride - 1)
    (hWide : ∀ x ∈ S, ∀ y ∈ S, x < y → stride * ((keep : ℤ) + (M : ℤ)) ≤ y - x) :
    Nonempty (WideFiniteCutCompression S M keep stride) := by
  classical
  have hM : (0 : ℤ) < M := Int.ofNat_lt.mpr M.pos
  have hKeepI : (0 : ℤ) < keep := Int.ofNat_lt.mpr hKeep
  have scalePhase (x : ℤ) : stride * x ≡ x [ZMOD (M : ℤ)] := by
    have h := (Int.ModEq.refl x).add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hStrideM x))
    convert h using 1 <;> ring
  induction S using Finset.induction_on_max with
  | empty =>
      refine ⟨⟨id, (stride * ·), ?_, scalePhase, by simp, by simp, by simp, by simp⟩⟩
      intro x y _
      rw [mul_sub]
  | insert b S hOld ih =>
      by_cases hNonempty : S.Nonempty
      · obtain ⟨C⟩ := ih (fun x hx y hy h => hWide x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) h)
        let a := S.max' hNonempty
        have ha : a ∈ S := Finset.max'_mem _ _
        have hMax (x : ℤ) (hx : x ∈ S) : x ≤ a := Finset.le_max' _ _ hx
        have hAb : a < b := hOld a ha
        have hSize := hWide a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_self _ _) hAb
        let rem := (b - a - (keep : ℤ)) % (M : ℤ)
        let gap := (keep : ℤ) + rem
        have hr0 : 0 ≤ rem := Int.emod_nonneg _ hM.ne'
        have hrM : rem < (M : ℤ) := Int.emod_lt_of_pos _ hM
        have hg0 : 0 < gap := by dsimp only [gap]; omega
        have hglo : (keep : ℤ) ≤ gap := by dsimp only [gap]; omega
        have hghi : gap ≤ (keep : ℤ) + (M : ℤ) := by dsimp only [gap]; omega
        have hRawM : (M : ℤ) ∣ b - a - gap := by
          refine ⟨(b - a - (keep : ℤ)) / (M : ℤ), ?_⟩
          have h := Int.emod_add_mul_ediv (b - a - (keep : ℤ)) (M : ℤ)
          dsimp only [gap, rem]
          omega
        let k := C.compressed a
        let extra := b - a - stride * gap
        have hExtra : 0 ≤ extra := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hghi (by omega)).trans hSize)
        have hExtraM : (M : ℤ) ∣ extra := by
          have hm := dvd_sub hRawM (dvd_mul_of_dvd_left hStrideM gap)
          convert hm using 1
          dsimp only [extra]
          ring
        let compress (x : ℤ) := if x = b then k + gap else C.compressed x
        let stretch (u : ℤ) := C.stretch u + if k < u then extra else 0
        have hOldComp (x : ℤ) (hx : x ∈ S) : compress x = C.compressed x := if_neg (hOld x hx).ne
        have hNewComp : compress b = k + gap := if_pos rfl
        have hOldK (x : ℤ) (hx : x ∈ S) : C.compressed x ≤ k := by
          rcases (hMax x hx).eq_or_lt with h | h
          · exact h ▸ le_rfl
          · have h' := C.cutGap x hx a ha h
            change (keep : ℤ) ≤ k - C.compressed x at h'
            omega
        have hTail (u : ℤ) (hu : k < u) : stretch u = b + stride * (u - (k + gap)) := by
          rw [show stretch u = C.stretch u + extra by simp only [stretch, if_pos hu],
            C.upperTail a ha hMax u hu.le]
          dsimp only [extra, k]
          ring
        have hb : b ∉ S := fun hb => (hOld b hb).false
        have hCard : ((insert b S).card : ℤ) = (S.card : ℤ) + 1 := by simp [Finset.card_insert_of_notMem hb]
        refine ⟨⟨compress, stretch, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro x y hxy
          have h := C.expands x y hxy
          dsimp only [stretch]
          split_ifs <;> omega
        · intro u
          by_cases hu : k < u
          · simpa only [stretch, if_pos hu, add_zero] using
              (C.phase u).add (Int.modEq_zero_iff_dvd.mpr hExtraM)
          · simpa only [stretch, if_neg hu, add_zero] using C.phase u
        · intro t ht
          rcases Finset.mem_insert.mp ht with ht | ht
          · subst t
            rw [hNewComp, hTail _ (by omega), sub_self, mul_zero, add_zero]
          · rw [hOldComp _ ht]
            simp only [stretch, if_neg (not_lt_of_ge (hOldK t ht)), add_zero, C.recovers t ht]
        · intro t ht
          have hK := C.bounded a ha
          change 0 ≤ k ∧ k ≤ (M : ℤ) + S.card * (keep + (M : ℤ)) at hK
          rw [hCard, add_mul, one_mul]
          rcases Finset.mem_insert.mp ht with ht | ht
          · subst t
            rw [hNewComp]
            exact ⟨by omega, by omega⟩
          · rw [hOldComp _ ht]
            have h := C.bounded t ht
            exact ⟨h.1, by omega⟩
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hxb | hx <;> rcases Finset.mem_insert.mp hy with hyb | hy
          · subst x; subst y; exact (lt_irrefl _ hxy).elim
          · subst x; exact ((hOld _ hy).not_gt hxy).elim
          · subst y
            rw [hOldComp _ hx, hNewComp]
            have h := hOldK x hx
            omega
          · rw [hOldComp _ hx, hOldComp _ hy]
            exact C.cutGap x hx y hy hxy
        · intro x hx hxMax u hu
          have he : x = b := by
            rcases Finset.mem_insert.mp hx with h | h
            · exact h
            · exact ((hOld x h).not_ge (hxMax b (Finset.mem_insert_self _ _))).elim
          subst x
          rw [hNewComp] at hu ⊢
          exact hTail u (by omega)
      · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNonempty
        subst S
        let k := b % (M : ℤ)
        let stretch (u : ℤ) := b + stride * (u - k)
        have hk0 : 0 ≤ k := Int.emod_nonneg _ hM.ne'
        have hkM : k < (M : ℤ) := Int.emod_lt_of_pos _ hM
        have hbM : (M : ℤ) ∣ b - k := by
          refine ⟨b / (M : ℤ), ?_⟩
          have h := Int.emod_add_mul_ediv b (M : ℤ)
          dsimp only [k]
          omega
        refine ⟨⟨fun _ => k, stretch, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro x y _
          dsimp only [stretch]
          exact le_of_eq (by ring)
        · intro u
          have hbPhase : b ≡ k [ZMOD (M : ℤ)] := by
            simpa only [sub_add_cancel, zero_add] using
              (Int.modEq_zero_iff_dvd.mpr hbM).add (Int.ModEq.refl k)
          convert hbPhase.add (scalePhase (u - k)) using 1 <;> dsimp only [stretch] <;> ring
        · intro t ht
          have h : t = b := by simpa using ht
          subst t
          simp [stretch]
        · intro t _
          have hCard : (insert b (∅ : Finset ℤ)).card = 1 := by simp
          rw [hCard, Nat.cast_one, one_mul]
          change 0 ≤ k ∧ k ≤ (M : ℤ) + ((keep : ℤ) + (M : ℤ))
          exact ⟨hk0, by omega⟩
        · intro x hx y hy h
          have hx' : x = b := by simpa using hx
          have hy' : y = b := by simpa using hy
          omega
        · intro x hx _ u _
          have h : x = b := by simpa using hx
          subst x
          rfl

namespace AuxiliaryBasePrimitiveCover

/-- A fixed finite cover can be stretched to late-wide prisms without
changing any of its primitive keys or their periodic normal axes. -/
theorem widen_by_stretch_with_endpoints {M : ℕ+} {minimum bound late : ℕ} {V : Finset (Site 3)}
    (F : AuxiliaryBasePrimitiveCover M minimum bound V)
    (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (hPer : ∀ j, AdmissibleChargeMesh M (φ j))
    (hWide : ∀ j (x y : ℤ), x < y → (late : ℤ) ≤ φ j y - φ j x)
    (hMin : 0 < minimum) :
    ∃ G : AuxiliaryBasePrimitiveCover M late bound (stretchRegion φ V),
      G.count = F.count ∧ (∀ p j, (late : ℤ) ≤ (G.box p).upper j - (G.box p).lower j) ∧
      ∀ p j, (∃ x, (G.box p).lower j = φ j x) ∧ (∃ y, (G.box p).upper j = φ j y) := by
  let box (p : Fin F.count) := stretchedLatticeBox φ (F.box p)
  have hPos (p : Fin F.count) (j : Fin 3) : (F.box p).lower j < (F.box p).upper j := by
    by_cases hj : j = F.normal p
    · exact hj ▸ (F.geometry p).supportPositive
    · exact lt_of_sub_pos ((Int.ofNat_lt.mpr hMin).trans_le ((F.geometry p).transverseFat j hj))
  have hFat (p : Fin F.count) (j : Fin 3) : (late : ℤ) ≤ (box p).upper j - (box p).lower j :=
    hWide j _ _ (hPos p j)
  have hBox (p : Fin F.count) : (box p).finsetCells = stretchRegion φ (F.box p).finsetCells :=
    (stretchRegion_box φ hφ _).symm
  refine ⟨{
    count := F.count
    count_le := F.count_le
    box := box
    normal := F.normal
    geometry := fun p => ⟨hφ _ (hPos p (F.normal p)),
      (hPer (F.normal p)).dvd_interval (M : ℤ) _ _ (dvd_refl _) (F.geometry p).supportPeriod,
      fun j _ => hFat p j⟩
    disjoint := fun p q hne => by
      change Disjoint (box p).finsetCells (box q).finsetCells
      rw [hBox, hBox]
      exact wireGridLiftCells_disjoint φ hφ (F.disjoint hne)
    cover := by simp only [hBox, ← stretchRegion_biUnion, F.cover] }, rfl, hFat,
      fun p j => ⟨⟨(F.box p).lower j, rfl⟩, ⟨(F.box p).upper j, rfl⟩⟩⟩



end AuxiliaryBasePrimitiveCover

end ContinuousRectangleTilings


