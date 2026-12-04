-- Prove2me | Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
-- name    : RectangleTilingsFiniteCutCompression
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:36:05.165474+00:00
-- url     : https://prove2.me/theorems/aa779e6a-b5b8-51b5-9daa-b456ea123751
-- title:
--   RectangleTilingsFiniteCutCompression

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
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching

/-! Simultaneous bounded compression of finitely many literal cuts. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Compress a finite cut set into a bounded lattice interval, retaining
all short distances and preserving the residue of every endpoint. The
ambient stretch is globally increasing, including between cuts. -/
structure FiniteCutCompression (S : Finset ℤ) (M : ℕ+) (keep : ℕ) where
  compressed : ℤ → ℤ
  stretch : ℤ → ℤ
  mono : StrictMono stretch
  phase : ∀ u : ℤ, Int.ModEq (M : ℤ) (stretch u) u
  recovers : ∀ t ∈ S, stretch (compressed t) = t
  bounded : ∀ t ∈ S, 0 ≤ compressed t ∧ compressed t ≤ (M : ℤ) + S.card * (keep + (M : ℤ))
  distances : ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
    min (keep : ℤ) (y - x) ≤ compressed y - compressed x ∧ compressed y - compressed x ≤ y - x
  upperTail : ∀ x ∈ S, (∀ y ∈ S, y ≤ x) →
    ∀ u ≥ compressed x, stretch u = u + x - compressed x

private theorem exists_retained_gap (M : ℕ+) (keep : ℕ) (hKeep : 0 < keep)
    (old : ℤ) (hOld : 0 < old) :
    ∃ gap : ℤ, 0 < gap ∧ min (keep : ℤ) old ≤ gap ∧ gap ≤ old ∧
      gap ≤ (keep : ℤ) + M ∧ (M : ℤ) ∣ old - gap := by
  have hm : (0 : ℤ) < M := by exact_mod_cast M.pos
  have hk : (0 : ℤ) < keep := by exact_mod_cast hKeep
  by_cases h : old ≤ (keep : ℤ)
  · exact ⟨old, hOld, min_le_right _ _, le_rfl, h.trans (by omega), by simp⟩
  · let r := (old - (keep : ℤ)) % (M : ℤ)
    have hr := Int.emod_nonneg (old - (keep : ℤ)) hm.ne'
    have hr' := Int.emod_lt_of_pos (old - (keep : ℤ)) hm
    have hq := Int.ediv_nonneg (show 0 ≤ old - (keep : ℤ) by omega) hm.le
    have hmul := mul_nonneg hm.le hq
    have he := Int.emod_add_mul_ediv (old - (keep : ℤ)) (M : ℤ)
    refine ⟨(keep : ℤ) + r, by dsimp [r]; omega, (min_le_left _ _).trans (by dsimp [r]; omega),
      by dsimp [r]; omega, by dsimp [r]; omega, ?_⟩
    refine ⟨(old - (keep : ℤ)) / (M : ℤ), ?_⟩
    dsimp [r]
    omega

private theorem min_add_le (B a b : ℤ) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min B (a + b) ≤ min B a + min B b := by
  omega

theorem exists_finiteCutCompression (S : Finset ℤ) (M : ℕ+) (keep : ℕ) (hKeep : 0 < keep) :
    Nonempty (FiniteCutCompression S M keep) := by
  classical
  have hm : (0 : ℤ) < M := by exact_mod_cast M.pos
  have hk : (0 : ℤ) ≤ keep := Int.natCast_nonneg _
  induction S using Finset.induction_on_max with
  | empty =>
    exact ⟨⟨id, id, strictMono_id, fun _ => Int.ModEq.refl _, by simp, by simp, by simp, by simp⟩⟩
  | insert b S hlt ih =>
    have hbS : b ∉ S := fun h => (lt_irrefl b) (hlt b h)
    by_cases hs : S.Nonempty
    · obtain ⟨C⟩ := ih
      let a := S.max' hs
      have haS : a ∈ S := Finset.max'_mem S hs
      have hab : a < b := hlt a haS
      have hMax (x : ℤ) (hx : x ∈ S) : x ≤ a := Finset.le_max' _ _ hx
      obtain ⟨gap, hgap, hGapLo, hGapHi, hGapBound, hDvd⟩ :=
        exists_retained_gap M keep hKeep (b - a) (by omega)
      let k := C.compressed a
      let extra := b - a - gap
      have hExtra : 0 ≤ extra := by dsimp [extra]; omega
      let compress (x : ℤ) := if x = b then k + gap else C.compressed x
      let stretch (u : ℤ) := C.stretch u + if k < u then extra else 0
      have hEqOld (x : ℤ) (hx : x ∈ S) : compress x = C.compressed x := by
        simp [compress, (hlt x hx).ne]
      have hEqNew : compress b = k + gap := by simp [compress]
      have hK (x : ℤ) (hx : x ∈ S) : C.compressed x ≤ k := by
        have h := (C.distances x hx a haS (hMax x hx)).1
        change min (keep : ℤ) (a - x) ≤ k - C.compressed x at h
        have hx' := hMax x hx
        omega
      have hStretchNew (u : ℤ) (hu : k < u) : stretch u = u + a - k + extra := by
        rw [show stretch u = C.stretch u + extra by simp [stretch, hu]]
        rw [C.upperTail a haS hMax u hu.le]
      have hCard : (↑(insert b S).card : ℤ) = (S.card : ℤ) + 1 := by
        rw [Finset.card_insert_of_notMem hbS, Nat.cast_add, Nat.cast_one]
      refine ⟨⟨compress, stretch, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro x y hxy
        have h := C.mono hxy
        dsimp [stretch]
        split_ifs <;> omega
      · intro u
        by_cases hu : k < u
        · simp only [stretch, if_pos hu]
          simpa only [add_zero] using (C.phase u).add (Int.modEq_zero_iff_dvd.mpr hDvd)
        · simpa [stretch, hu] using C.phase u
      · intro t ht
        rcases Finset.mem_insert.mp ht with ht | ht
        · subst t
          rw [hEqNew, hStretchNew _ (by omega)]
          dsimp [extra]
          omega
        · rw [hEqOld _ ht]
          simp [stretch, not_lt_of_ge (hK t ht), C.recovers t ht]
      · intro t ht
        rcases Finset.mem_insert.mp ht with ht | ht
        · subst t
          rw [hEqNew, hCard, add_mul, one_mul]
          have h := C.bounded a haS
          change 0 ≤ k ∧ k ≤ (M : ℤ) + S.card * (keep + (M : ℤ)) at h
          omega
        · rw [hEqOld _ ht, hCard, add_mul, one_mul]
          have h := C.bounded t ht
          omega
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxb | hx <;> rcases Finset.mem_insert.mp hy with hyb | hy
        · subst x
          subst y
          simp
        · subst x
          exact (not_le_of_gt (hlt _ hy) hxy).elim
        · subst y
          rw [hEqOld _ hx, hEqNew]
          have hxa := hMax x hx
          have h := C.distances x hx a haS hxa
          have he := min_add_le (keep : ℤ) (a - x) (b - a) hk (by omega) (by omega)
          rw [show a - x + (b - a) = b - x by ring] at he
          change min (keep : ℤ) (a - x) ≤ k - C.compressed x ∧ k - C.compressed x ≤ a - x at h
          omega
        · rw [hEqOld _ hx, hEqOld _ hy]
          exact C.distances x hx y hy hxy
      · intro x hx hMax' u hu
        have hxB : x = b := by
          rcases Finset.mem_insert.mp hx with hx | hx
          · exact hx
          · exact (not_le_of_gt (hlt x hx) (hMax' b (Finset.mem_insert_self _ _))).elim
        subst x
        rw [hEqNew] at hu ⊢
        rw [hStretchNew _ (by omega)]
        dsimp [extra]
        omega
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      let k := b % (M : ℤ)
      let compress := fun _ : ℤ => k
      let stretch := fun u : ℤ => u + b - k
      have hk' : 0 ≤ k := Int.emod_nonneg _ hm.ne'
      have hk'' : k < (M : ℤ) := Int.emod_lt_of_pos _ hm
      have hd : (M : ℤ) ∣ b - k := by
        refine ⟨b / (M : ℤ), ?_⟩
        have h := Int.emod_add_mul_ediv b (M : ℤ)
        dsimp [k]
        omega
      refine ⟨⟨compress, stretch, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro x y h
        dsimp [stretch]
        omega
      · intro u
        have h := (Int.ModEq.refl (n := (M : ℤ)) u).add (Int.modEq_zero_iff_dvd.mpr hd)
        simpa [stretch, ← add_sub_assoc] using h
      · intro t ht
        have he : t = b := by simpa using ht
        simp [compress, stretch, he]
      · intro t _
        simp [compress]
        omega
      · intro x hx y hy _
        have ex : x = b := by simpa using hx
        have ey : y = b := by simpa using hy
        simp [compress, ex, ey]
      · intro x hx _ u _
        have h : x = b := by simpa using hx
        simp [stretch, compress, h]

namespace FiniteCutCompression

variable {S : Finset ℤ} {M : ℕ+} {keep : ℕ} (C : FiniteCutCompression S M keep)

theorem admissible : AdmissibleChargeMesh (M : ℕ) C.stretch := by
  intro t
  simpa using (C.phase (t + 1)).sub (C.phase t)

theorem compressed_phase {t : ℤ} (ht : t ∈ S) : Int.ModEq (M : ℤ) (C.compressed t) t := by
  have h := C.phase (C.compressed t)
  rw [C.recovers t ht] at h
  exact h.symm



theorem compressed_le_iff {x y : ℤ} (hx : x ∈ S) (hy : y ∈ S) :
    C.compressed x ≤ C.compressed y ↔ x ≤ y := by
  rw [← C.mono.le_iff_le, C.recovers x hx, C.recovers y hy]

end FiniteCutCompression

end ContinuousRectangleTilings


