-- Prove2me | Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
-- name    : RectangleTilingsSparseDetours
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:25.435948+00:00
-- url     : https://prove2.me/theorems/24cdb71d-f224-5302-8026-022ff2d72f69
-- title:
--   RectangleTilingsSparseDetours

import Mathlib.Tactic.FinCases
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
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-!
# Five-move sparse planar detours

Finite forbidden-interval counting chooses globally clear vertical and
horizontal corridors. Only the first and last moves use endpoint isolation.
All literal swept rectangles retain the requested obstacle and boundary gaps.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.SparseDetours

def stride (M B0 a g : ℕ) : ℤ :=
  roundUpMultiple M ((B0 + a + 2 * g + 2 * M : ℕ) : ℤ)

def reach (P M B0 a g : ℕ) : ℤ := (P : ℤ) * stride M B0 a g

def isolation (P M B0 a g : ℕ) : ℤ :=
  ((P : ℤ) + 2) * stride M B0 a g + 2 * (a : ℤ) + 2 * (g : ℤ)

def corridorClear (a g : ℕ) (O : HalfOpenLatticeBox 2) (axis : Fin 2) (z : ℤ) : Prop :=
  z + (a : ℤ) + g ≤ O.lower axis ∨ O.upper axis + g ≤ z

private theorem exists_clear_candidate {ι : Type*} (T : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (P B0 a g : ℕ) (axis : Fin 2) (hcard : T.card ≤ P)
    (hwidth : ∀ t ∈ T, (O t).upper axis - (O t).lower axis ≤ (B0 : ℤ))
    (candidate : Fin (P + 1) → ℤ)
    (hsep : ∀ i j, i.val < j.val →
      candidate i + ((B0 + a + 2 * g : ℕ) : ℤ) < candidate j ∨
        candidate j + ((B0 + a + 2 * g : ℕ) : ℤ) < candidate i) :
    ∃ k, ∀ t ∈ T, corridorClear a g (O t) axis (candidate k) := by
  classical
  by_contra! h
  choose excluded hmem hbad using h
  have hinj : Function.Injective excluded := by
    intro i j he
    have hi := hbad i
    have hj := hbad j
    unfold corridorClear at hi hj
    push Not at hi hj
    rw [← he] at hj
    have hw := hwidth (excluded i) (hmem i)
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · have hs := hsep i j hij
      push_cast at hs
      rcases hs with hs | hs <;> omega
    · exact Fin.ext hij
    · have hs := hsep j i hji
      push_cast at hs
      rcases hs with hs | hs <;> omega
  have hc := Finset.card_le_card_of_injOn excluded
    (s := (Finset.univ : Finset (Fin (P + 1)))) (t := T) (fun i _ => hmem i) hinj.injOn
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- A globally clear residue-correct corridor exists within a fixed
distance of any endpoint, choosing the inward search direction. -/
theorem exists_corridor_near {ι : Type*} (T : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (P M B0 a g : ℕ) (hM : 0 < M) (axis : Fin 2) (hcard : T.card ≤ P)
    (hwidth : ∀ t ∈ T, (O t).upper axis - (O t).lower axis ≤ (B0 : ℤ))
    (lo hi anchor : ℤ) (hanchor : lo ≤ anchor ∧ anchor ≤ hi)
    (hroom : 2 * reach P M B0 a g ≤ hi - lo) :
    ∃ z : ℤ, lo ≤ z ∧ z ≤ hi ∧ |z - anchor| ≤ reach P M B0 a g ∧
      Int.ModEq (M : ℤ) z anchor ∧ ∀ t ∈ T, corridorClear a g (O t) axis z := by
  classical
  let E := stride M B0 a g
  let R := reach P M B0 a g
  obtain ⟨hEdvd, hElo, _⟩ := roundUpMultiple_spec hM
    (((B0 + a + 2 * g + 2 * M : ℕ) : ℤ))
  have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
  have hE : ((B0 + a + 2 * g : ℕ) : ℤ) < E := by
    dsimp [E, stride]
    push_cast at hElo ⊢
    omega
  have hE0 : 0 ≤ E := by have hp := Int.natCast_nonneg (B0 + a + 2 * g); omega
  have hR0 : 0 ≤ R := mul_nonneg (Int.natCast_nonneg _) hE0
  let forward : Prop := anchor + R ≤ hi
  let candidate (k : Fin (P + 1)) :=
    if forward then anchor + (k.val : ℤ) * E else anchor - (k.val : ℤ) * E
  have hkbound (k : Fin (P + 1)) : 0 ≤ (k.val : ℤ) * E ∧ (k.val : ℤ) * E ≤ R := by
    refine ⟨mul_nonneg (Int.natCast_nonneg _) hE0, ?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ k.isLt) hE0
  have hsep (i j : Fin (P + 1)) (hij : i.val < j.val) :
      candidate i + ((B0 + a + 2 * g : ℕ) : ℤ) < candidate j ∨
        candidate j + ((B0 + a + 2 * g : ℕ) : ℤ) < candidate i := by
    have hmul := mul_le_mul_of_nonneg_right (show (i.val : ℤ) + 1 ≤ (j.val : ℤ) by omega) hE0
    rw [add_mul, one_mul] at hmul
    by_cases hf : forward
    · left
      simp only [candidate, if_pos hf]
      omega
    · right
      simp only [candidate, if_neg hf]
      omega
  obtain ⟨k, hclear⟩ := exists_clear_candidate T O P B0 a g axis hcard hwidth candidate hsep
  have hk := hkbound k
  have hstep : (M : ℤ) ∣ (k.val : ℤ) * E := dvd_mul_of_dvd_right hEdvd _
  refine ⟨candidate k, ?_, ?_, ?_, ?_, hclear⟩
  · by_cases hf : forward
    · simp only [candidate, if_pos hf]
      omega
    · have hb : anchor - R ≥ lo := by dsimp only [forward] at hf; omega
      simp only [candidate, if_neg hf]
      omega
  · by_cases hf : forward
    · change anchor + R ≤ hi at hf
      simp only [candidate, if_pos (show forward from hf)]
      omega
    · simp only [candidate, if_neg hf]
      omega
  · apply abs_le.mpr
    by_cases hf : forward <;> simp only [candidate, hf, if_true, if_false] <;> omega
  · by_cases hf : forward
    · have hm := (Int.ModEq.refl anchor).add (Int.modEq_zero_iff_dvd.mpr hstep)
      simpa only [candidate, if_pos hf, add_zero] using hm
    · have hm := (Int.ModEq.refl anchor).sub (Int.modEq_zero_iff_dvd.mpr hstep)
      simpa only [candidate, if_neg hf, sub_zero] using hm

def point (x y : ℤ) : Site 2 := ![x, y]

def square (a : ℕ) (p : Site 2) : HalfOpenLatticeBox 2 := ⟨p, fun i => p i + (a : ℤ)⟩

def sweptRectangle (a : ℕ) (p q : Site 2) : HalfOpenLatticeBox 2 :=
  ⟨fun i => min (p i) (q i), fun i => max (p i) (q i) + (a : ℤ)⟩

theorem sweptRectangle_comm (a : ℕ) (p q : Site 2) : sweptRectangle a p q = sweptRectangle a q p := by
  ext i <;> simp [sweptRectangle, min_comm, max_comm]

def BoundaryMargin (a g : ℕ) (B : HalfOpenLatticeBox 2) (p : Site 2) : Prop :=
  ∀ i, B.lower i + (g : ℤ) ≤ p i ∧ p i + (a : ℤ) + g ≤ B.upper i

theorem sweptRectangle_boundaryMargin (a g : ℕ) (B : HalfOpenLatticeBox 2) (p q : Site 2)
    (hp : BoundaryMargin a g B p) (hq : BoundaryMargin a g B q) :
    ∀ i, B.lower i + (g : ℤ) ≤ (sweptRectangle a p q).lower i ∧
      (sweptRectangle a p q).upper i + (g : ℤ) ≤ B.upper i := by
  intro i
  change B.lower i + (g : ℤ) ≤ min (p i) (q i) ∧ max (p i) (q i) + (a : ℤ) + g ≤ B.upper i
  refine ⟨le_min (hp i).1 (hq i).1, ?_⟩
  have hh : max (p i) (q i) ≤ B.upper i - (a : ℤ) - g := max_le (by have := (hp i).2; omega)
    (by have := (hq i).2; omega)
  omega

theorem sweptRectangle_clear_of_corridor (a g : ℕ) (O : HalfOpenLatticeBox 2)
    (axis : Fin 2) (p q : Site 2) (heq : p axis = q axis)
    (hclear : corridorClear a g O axis (p axis)) :
    (sweptRectangle a p q).SeparatedBy O (g : ℤ) := by
  refine ⟨axis, ?_⟩
  simpa only [sweptRectangle, ← heq, min_self, max_self] using hclear

theorem sweptRectangle_clear_of_isolation (a g : ℕ) (R : ℤ) (hR : 0 ≤ R)
    (O : HalfOpenLatticeBox 2) (p q : Site 2)
    (hsep : (square a p).SeparatedBy O (R + (g : ℤ)))
    (hnear : ∀ i, |q i - p i| ≤ R) : (sweptRectangle a p q).SeparatedBy O (g : ℤ) := by
  obtain ⟨i, hsep | hsep⟩ := hsep
  · refine ⟨i, Or.inl ?_⟩
    have hn := (abs_le.mp (hnear i)).2
    have hm : max (p i) (q i) ≤ p i + R := max_le (by omega) (by omega)
    change max (p i) (q i) + (a : ℤ) + g ≤ O.lower i
    change p i + (a : ℤ) + (R + (g : ℤ)) ≤ O.lower i at hsep
    omega
  · refine ⟨i, Or.inr ?_⟩
    have hn := (abs_le.mp (hnear i)).1
    have hm : p i - R ≤ min (p i) (q i) := le_min (by omega) (by omega)
    change O.upper i + (g : ℤ) ≤ min (p i) (q i)
    change O.upper i + (R + (g : ℤ)) ≤ p i at hsep
    omega

private theorem separatedBy_of_le {A O : HalfOpenLatticeBox 2} {small large : ℤ}
    (h : A.SeparatedBy O large) (hle : small ≤ large) : A.SeparatedBy O small := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩

theorem reach_nonneg (P M B0 a g : ℕ) (hM : 0 < M) : 0 ≤ reach P M B0 a g := by
  have h := (roundUpMultiple_spec hM (((B0 + a + 2 * g + 2 * M : ℕ) : ℤ))).2.1
  exact mul_nonneg (Int.natCast_nonneg _) ((Int.natCast_nonneg _).trans h)

theorem isolation_ge_reach_gap (P M B0 a g : ℕ) (hM : 0 < M) :
    reach P M B0 a g + (g : ℤ) ≤ isolation P M B0 a g := by
  have hE := (roundUpMultiple_spec hM (((B0 + a + 2 * g + 2 * M : ℕ) : ℤ))).2.1
  have hE0 : 0 ≤ stride M B0 a g := (Int.natCast_nonneg _).trans hE
  have ha0 := Int.natCast_nonneg a
  have hg0 := Int.natCast_nonneg g
  dsimp [reach, isolation]
  rw [add_mul]
  omega

/-- Six vertices, in the order horizontal, vertical, horizontal,
vertical, horizontal. Coincident consecutive vertices are allowed. -/
def vertex (p q : Site 2) (xs xt y : ℤ) : Fin 6 → Site 2 :=
  ![p, point xs (p 1), point xs y, point xt y, point xt (q 1), q]

def segment (a : ℕ) (p q : Site 2) (xs xt y : ℤ) (k : Fin 5) : HalfOpenLatticeBox 2 :=
  sweptRectangle a (vertex p q xs xt y k.castSucc) (vertex p q xs xt y k.succ)

@[simp] theorem vertex_source (p q : Site 2) (xs xt y : ℤ) : vertex p q xs xt y 0 = p := rfl
@[simp] theorem vertex_target (p q : Site 2) (xs xt y : ℤ) : vertex p q xs xt y 5 = q := rfl

theorem vertex_straight (p q : Site 2) (xs xt y : ℤ) (k : Fin 5) :
    vertex p q xs xt y k.castSucc 0 = vertex p q xs xt y k.succ 0 ∨
      vertex p q xs xt y k.castSucc 1 = vertex p q xs xt y k.succ 1 := by
  fin_cases k <;> simp [vertex, point]

private theorem point_margin (a g : ℕ) (B : HalfOpenLatticeBox 2) (x y : ℤ)
    (hx : B.lower 0 + (g : ℤ) ≤ x ∧ x + (a : ℤ) + g ≤ B.upper 0)
    (hy : B.lower 1 + (g : ℤ) ≤ y ∧ y + (a : ℤ) + g ≤ B.upper 1) :
    BoundaryMargin a g B (point x y) := by
  intro i
  fin_cases i
  · exact hx
  · exact hy

private theorem vertex_margin (a g : ℕ) (B : HalfOpenLatticeBox 2) (p q : Site 2) (xs xt y : ℤ)
    (hp : BoundaryMargin a g B p) (hq : BoundaryMargin a g B q)
    (hxs : B.lower 0 + (g : ℤ) ≤ xs ∧ xs + (a : ℤ) + g ≤ B.upper 0)
    (hxt : B.lower 0 + (g : ℤ) ≤ xt ∧ xt + (a : ℤ) + g ≤ B.upper 0)
    (hy : B.lower 1 + (g : ℤ) ≤ y ∧ y + (a : ℤ) + g ≤ B.upper 1) :
    ∀ k, BoundaryMargin a g B (vertex p q xs xt y k) := by
  intro k
  fin_cases k
  · exact hp
  · exact point_margin a g B xs (p 1) hxs (hp 1)
  · exact point_margin a g B xs y hxs hy
  · exact point_margin a g B xt y hxt hy
  · exact point_margin a g B xt (q 1) hxt (hq 1)
  · exact hq

private theorem vertex_residue (M : ℕ) (p q : Site 2) (xs xt y : ℤ)
    (hpq : ∀ i, Int.ModEq (M : ℤ) (p i) (q i))
    (hxs : Int.ModEq (M : ℤ) xs (p 0)) (hxt : Int.ModEq (M : ℤ) xt (q 0))
    (hy : Int.ModEq (M : ℤ) y (p 1)) :
    ∀ k i, Int.ModEq (M : ℤ) (vertex p q xs xt y k i) (p i) := by
  intro k i
  have hxt' := hxt.trans (hpq 0).symm
  fin_cases k
  · exact Int.ModEq.refl _
  · fin_cases i
    · exact hxs
    · exact Int.ModEq.refl _
  · fin_cases i
    · exact hxs
    · exact hy
  · fin_cases i
    · exact hxt'
    · exact hy
  · fin_cases i
    · exact hxt'
    · exact (hpq 1).symm
  · exact (hpq i).symm

/-- The complete five-motion detour. Its search scale and endpoint
isolation depend only on the obstacle count/size bounds and the fixed
period, particle width and clearance, never on the base side lengths. -/
theorem exists_five_move_detour {ι : Type*} (T : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (P M B0 a g : ℕ) (hM : 0 < M) (hcard : T.card ≤ P)
    (hwidth : ∀ t ∈ T, ∀ i, (O t).upper i - (O t).lower i ≤ (B0 : ℤ))
    (B : HalfOpenLatticeBox 2) (p q : Site 2)
    (hp : BoundaryMargin a g B p) (hq : BoundaryMargin a g B q)
    (hpq : ∀ i, Int.ModEq (M : ℤ) (p i) (q i))
    (hroom : ∀ i, 2 * reach P M B0 a g + (a : ℤ) + 2 * (g : ℤ) ≤ B.upper i - B.lower i)
    (hpsep : ∀ t ∈ T, (square a p).SeparatedBy (O t) (isolation P M B0 a g))
    (hqsep : ∀ t ∈ T, (square a q).SeparatedBy (O t) (isolation P M B0 a g)) :
    ∃ xs xt y : ℤ,
      (∀ k, BoundaryMargin a g B (vertex p q xs xt y k)) ∧
      (∀ k : Fin 5,
        vertex p q xs xt y k.castSucc 0 = vertex p q xs xt y k.succ 0 ∨
          vertex p q xs xt y k.castSucc 1 = vertex p q xs xt y k.succ 1) ∧
      (∀ (k : Fin 5) i, Int.ModEq (M : ℤ) (vertex p q xs xt y k.castSucc i)
        (vertex p q xs xt y k.succ i)) ∧
      (∀ k t, t ∈ T → (segment a p q xs xt y k).SeparatedBy (O t) (g : ℤ)) ∧
      (∀ k i, B.lower i + (g : ℤ) ≤ (segment a p q xs xt y k).lower i ∧
        (segment a p q xs xt y k).upper i + (g : ℤ) ≤ B.upper i) ∧
      (|xs - p 0| ≤ reach P M B0 a g ∧ |xt - q 0| ≤ reach P M B0 a g) := by
  have room (i : Fin 2) : 2 * reach P M B0 a g ≤
      (B.upper i - (a : ℤ) - g) - (B.lower i + (g : ℤ)) := by have := hroom i; omega
  obtain ⟨xs, hxsl, hxsu, hxsnear, hxsmod, hxsclear⟩ := exists_corridor_near T O P M B0 a g hM 0 hcard
    (fun t ht => hwidth t ht 0) (B.lower 0 + (g : ℤ)) (B.upper 0 - (a : ℤ) - g) (p 0)
    ⟨(hp 0).1, by have := (hp 0).2; omega⟩ (room 0)
  obtain ⟨xt, hxtl, hxtu, hxtnear, hxtmod, hxtclear⟩ := exists_corridor_near T O P M B0 a g hM 0 hcard
    (fun t ht => hwidth t ht 0) (B.lower 0 + (g : ℤ)) (B.upper 0 - (a : ℤ) - g) (q 0)
    ⟨(hq 0).1, by have := (hq 0).2; omega⟩ (room 0)
  obtain ⟨y, hyl, hyu, _, hymod, hyclear⟩ := exists_corridor_near T O P M B0 a g hM 1 hcard
    (fun t ht => hwidth t ht 1) (B.lower 1 + (g : ℤ)) (B.upper 1 - (a : ℤ) - g) (p 1)
    ⟨(hp 1).1, by have := (hp 1).2; omega⟩ (room 1)
  have hm := vertex_margin a g B p q xs xt y hp hq
    ⟨hxsl, by omega⟩ ⟨hxtl, by omega⟩ ⟨hyl, by omega⟩
  have hr := vertex_residue M p q xs xt y hpq hxsmod hxtmod hymod
  have hR0 := reach_nonneg P M B0 a g hM
  have hIso := isolation_ge_reach_gap P M B0 a g hM
  refine ⟨xs, xt, y, hm, vertex_straight p q xs xt y,
    fun k i => (hr k.castSucc i).trans (hr k.succ i).symm, ?_, ?_, hxsnear, hxtnear⟩
  · intro k t ht
    fin_cases k
    · change (sweptRectangle a p (point xs (p 1))).SeparatedBy (O t) (g : ℤ)
      apply sweptRectangle_clear_of_isolation a g _ hR0 _ _ _
        (separatedBy_of_le (hpsep t ht) hIso)
      intro i
      fin_cases i
      · exact hxsnear
      · change |p 1 - p 1| ≤ reach P M B0 a g
        simpa only [sub_self, abs_zero] using hR0
    · exact sweptRectangle_clear_of_corridor a g (O t) 0 (point xs (p 1)) (point xs y) rfl (hxsclear t ht)
    · exact sweptRectangle_clear_of_corridor a g (O t) 1 (point xs y) (point xt y) rfl (hyclear t ht)
    · exact sweptRectangle_clear_of_corridor a g (O t) 0 (point xt y) (point xt (q 1)) rfl (hxtclear t ht)
    · change (sweptRectangle a (point xt (q 1)) q).SeparatedBy (O t) (g : ℤ)
      rw [sweptRectangle_comm]
      apply sweptRectangle_clear_of_isolation a g _ hR0 _ _ _
        (separatedBy_of_le (hqsep t ht) hIso)
      intro i
      fin_cases i
      · exact hxtnear
      · change |q 1 - q 1| ≤ reach P M B0 a g
        simpa only [sub_self, abs_zero] using hR0
  · intro k
    exact sweptRectangle_boundaryMargin a g B _ _ (hm k.castSucc) (hm k.succ)

/-- Every nonzero residue-preserving displacement is at least one full
period, so cutoff ≤ M suffices for all nonconstant motions. -/
theorem residue_displacement_ge_period (M : ℕ) (x y : ℤ)
    (hmod : Int.ModEq (M : ℤ) x y) (hne : x ≠ y) : (M : ℤ) ≤ |y - x| := by
  have hp : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  exact Int.le_of_dvd hp ((dvd_abs _ _).mpr (Int.modEq_iff_dvd.mp hmod))



end ContinuousRectangleTilings.SparseDetours


