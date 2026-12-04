-- Prove2me | Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan
-- name    : RectangleTilingsParticleTransportPlan
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:47.200865+00:00
-- url     : https://prove2.me/theorems/02e73ea4-6589-5cca-ada4-e620e45f47ba
-- title:
--   RectangleTilingsParticleTransportPlan

import Mathlib.Data.Fintype.EquivFin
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
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! # Two-leg sparse transport through fresh parking

There are exactly twice as many scheduled moves as particles. Every move
changes only its selected particle. Fresh parking avoids both complete
endpoint configurations, so the endpoint configurations may overlap.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleTransportPlan

open SparseDetours

variable {N : ℕ}

def configuration (p r q : Fin N → Site 2) (t : ℕ) (i : Fin N) : Site 2 :=
  if t ≤ i.val then p i else if t ≤ N + i.val then r i else q i

def movingIndex (t : Fin (2 * N)) : Fin N :=
  if h : t.val < N then ⟨t.val, h⟩ else ⟨t.val - N, by omega⟩

theorem configuration_start (p r q : Fin N → Site 2) :
    configuration p r q 0 = p := by
  funext i
  simp [configuration]

theorem configuration_finish (p r q : Fin N → Site 2) :
    configuration p r q (2 * N) = q := by
  funext i
  have hi := i.isLt
  simp only [configuration]
  split_ifs <;> first | rfl | omega

theorem configuration_first_leg (p r q : Fin N → Site 2) (t : ℕ) (ht : t ≤ N)
    (i : Fin N) : configuration p r q t i = if t ≤ i.val then p i else r i := by
  simp only [configuration]
  split_ifs <;> first | rfl | omega

theorem configuration_second_leg (p r q : Fin N → Site 2) (t : ℕ) (ht : N ≤ t)
    (i : Fin N) : configuration p r q t i = if t ≤ N + i.val then r i else q i := by
  have hi := i.isLt
  simp only [configuration]
  split_ifs <;> first | rfl | omega





theorem movingIndex_eq_iff (t : Fin (2 * N)) (i : Fin N) :
    movingIndex t = i ↔ t.val = i.val ∨ t.val = N + i.val := by
  simp only [movingIndex]
  split_ifs with h
  · constructor
    · intro he
      exact Or.inl (congrArg Fin.val he)
    · rintro (he | he)
      · exact Fin.ext he
      · omega
  · constructor
    · intro he
      have hh := congrArg Fin.val he
      simp only at hh
      right
      omega
    · rintro (he | he)
      · have hi := i.isLt
        omega
      · apply Fin.ext
        simp only
        omega

theorem configuration_step_unchanged (p r q : Fin N → Site 2)
    (t : Fin (2 * N)) (i : Fin N) (hi : i ≠ movingIndex t) :
    configuration p r q (t.val + 1) i = configuration p r q t.val i := by
  have hn := (movingIndex_eq_iff t i).not.mp (Ne.symm hi)
  push Not at hn
  simp only [configuration]
  split_ifs <;> first | rfl | omega





def Separated (a S : ℕ) (p : Fin N → Site 2) : Prop :=
  ∀ i j, i ≠ j → (square a (p i)).SeparatedBy (square a (p j)) (S : ℤ)

def ClearOf {ι : Type*} (a S : ℕ) (p : Fin N → Site 2)
    (F : Finset ι) (O : ι → HalfOpenLatticeBox 2) : Prop :=
  ∀ i t, t ∈ F → (square a (p i)).SeparatedBy (O t) (S : ℤ)

theorem separated_symm {A B : HalfOpenLatticeBox 2} {s : ℤ}
    (h : A.SeparatedBy B s) : B.SeparatedBy A s := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

structure FreshParking {ι : Type*} (p q : Fin N → Site 2)
    (base : HalfOpenLatticeBox 2) (F : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (a S M : ℕ) where
  anchor : Fin N → Site 2
  residue : ∀ i j, Int.ModEq (M : ℤ) (anchor i j) (p i j)
  margin : ∀ i, BoundaryMargin a S base (anchor i)
  separated : Separated a S anchor
  clear : ClearOf a S anchor F O
  clear_input : ∀ i j, (square a (anchor i)).SeparatedBy (square a (p j)) (S : ℤ)
  clear_output : ∀ i j, (square a (anchor i)).SeparatedBy (square a (q j)) (S : ℤ)

/-- The forbidden rectangles need not be mutually disjoint, and input
and output squares need not be disjoint from one another. -/
theorem exists_freshParking {ι : Type*} (p q : Fin N → Site 2)
    (base : HalfOpenLatticeBox 2) (F : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (a S M Q P B₀ : ℕ) (hM : 0 < M) (hF : F.card ≤ Q) (hN : N ≤ P)
    (hO : ∀ t ∈ F, ∀ j, (O t).upper j - (O t).lower j ≤ (B₀ : ℤ))
    (hbase : ∀ j,
      (ParticleParking.threshold (Q + 2 * P) P (max B₀ a) M S : ℤ) ≤
        base.upper j - base.lower j) :
    Nonempty (FreshParking p q base F O a S M) := by
  classical
  let obstacles : Finset (ι ⊕ (Fin N ⊕ Fin N)) := F.disjSum Finset.univ
  let boxes : ι ⊕ (Fin N ⊕ Fin N) → HalfOpenLatticeBox 2 :=
    Sum.elim O (Sum.elim (fun i => square a (p i)) (fun i => square a (q i)))
  have hcard : obstacles.card ≤ Q + 2 * P := by
    dsimp only [obstacles]
    simp only [Finset.card_disjSum, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  have hB : (B₀ : ℤ) ≤ (max B₀ a : ℕ) := by exact_mod_cast Nat.le_max_left B₀ a
  have ha : (a : ℤ) ≤ (max B₀ a : ℕ) := by exact_mod_cast Nat.le_max_right B₀ a
  have hwidth : ∀ t ∈ obstacles, ∀ j,
      (boxes t).upper j - (boxes t).lower j ≤ (max B₀ a : ℕ) := by
    intro t ht j
    rcases t with t | (i | i)
    · have ht' : t ∈ F := by simpa only [obstacles, Finset.inl_mem_disjSum] using ht
      exact (hO t ht' j).trans hB
    · change p i j + (a : ℤ) - p i j ≤ (max B₀ a : ℕ)
      omega
    · change q i j + (a : ℤ) - q i j ≤ (max B₀ a : ℕ)
      omega
  obtain ⟨r, hres, hmargin, _, hclear, hsep⟩ :=
    ParticleParking.exists_simultaneous_residue_parking base obstacles boxes
      (Finset.univ : Finset (Fin N)) (fun _ _ => a) p
      (Q + 2 * P) P (max B₀ a) M S hM hcard (by simpa using hN)
      hwidth (fun _ _ _ => Nat.le_max_right B₀ a) hbase
  refine ⟨⟨r, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    exact hres i (Finset.mem_univ _) j
  · intro i
    exact hmargin i (Finset.mem_univ _)
  · intro i j hij
    exact hsep i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  · intro i t ht
    exact hclear i (Finset.mem_univ _) (Sum.inl t) (by
      simpa only [obstacles, Finset.inl_mem_disjSum] using ht)
  · intro i j
    exact hclear i (Finset.mem_univ _) (Sum.inr (Sum.inl j)) (by simp [obstacles])
  · intro i j
    exact hclear i (Finset.mem_univ _) (Sum.inr (Sum.inr j)) (by simp [obstacles])

theorem configuration_separated {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M)
    (hp : Separated a S p) (hq : Separated a S q) (t : ℕ) :
    Separated a S (configuration p R.anchor q t) := by
  intro i j hij
  by_cases ht : t ≤ N
  · rw [configuration_first_leg _ _ _ _ ht, configuration_first_leg _ _ _ _ ht]
    split_ifs with hi hj
    · exact hp i j hij
    · exact separated_symm (R.clear_input j i)
    · exact R.clear_input i j
    · exact R.separated i j hij
  · have ht' : N ≤ t := by omega
    rw [configuration_second_leg _ _ _ _ ht', configuration_second_leg _ _ _ _ ht']
    split_ifs with hi hj
    · exact R.separated i j hij
    · exact R.clear_output i j
    · exact separated_symm (R.clear_output j i)
    · exact hq i j hij

theorem configuration_clear {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M)
    (hp : ClearOf a S p F O) (hq : ClearOf a S q F O) (t : ℕ) :
    ClearOf a S (configuration p R.anchor q t) F O := by
  intro i k hk
  simp only [configuration]
  split_ifs
  · exact hp i k hk
  · exact R.clear i k hk
  · exact hq i k hk

theorem configuration_margin {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M g : ℕ} (R : FreshParking p q base F O a S M) (hg : g ≤ S)
    (hp : ∀ i, BoundaryMargin a g base (p i))
    (hq : ∀ i, BoundaryMargin a g base (q i)) (t : ℕ) (i : Fin N) :
    BoundaryMargin a g base (configuration p R.anchor q t i) := by
  simp only [configuration]
  split_ifs
  · exact hp i
  · intro j
    have hh := R.margin i j
    have hcast : (g : ℤ) ≤ S := by exact_mod_cast hg
    constructor <;> omega
  · exact hq i

theorem configuration_residue {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M)
    (hpq : ∀ i j, Int.ModEq (M : ℤ) (p i j) (q i j)) (t : ℕ) (i : Fin N) (j : Fin 2) :
    Int.ModEq (M : ℤ) (configuration p R.anchor q t i j) (p i j) := by
  simp only [configuration]
  split_ifs
  · exact Int.ModEq.refl _
  · exact R.residue i j
  · exact (hpq i j).symm

theorem separated_injective {a S : ℕ} (ha : 0 < a) {p : Fin N → Site 2}
    (hp : Separated a S p) : Function.Injective p := by
  intro i j he
  by_contra hij
  obtain ⟨k, h | h⟩ := hp i j hij
  all_goals
    rw [he] at h
    change p j k + (a : ℤ) + S ≤ p j k at h
    have hapos : (0 : ℤ) < a := by exact_mod_cast ha
    have hS : (0 : ℤ) ≤ S := Int.natCast_nonneg _
    omega



theorem moving_endpoints_clear_stationary {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M)
    (hp : Separated a S p) (hq : Separated a S q) (t : Fin (2 * N))
    (j : Fin N) (hj : j ≠ movingIndex t) :
    (square a (configuration p R.anchor q t.val (movingIndex t))).SeparatedBy
      (square a (configuration p R.anchor q t.val j)) (S : ℤ) ∧
    (square a (configuration p R.anchor q (t.val + 1) (movingIndex t))).SeparatedBy
      (square a (configuration p R.anchor q t.val j)) (S : ℤ) := by
  refine ⟨configuration_separated R hp hq _ _ _ (Ne.symm hj), ?_⟩
  rw [← configuration_step_unchanged p R.anchor q t j hj]
  exact configuration_separated R hp hq _ _ _ (Ne.symm hj)

theorem configuration_step_residue {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M)
    (hpq : ∀ i j, Int.ModEq (M : ℤ) (p i j) (q i j))
    (t : Fin (2 * N)) (j : Fin 2) :
    Int.ModEq (M : ℤ) (configuration p R.anchor q t.val (movingIndex t) j)
      (configuration p R.anchor q (t.val + 1) (movingIndex t) j) :=
  (configuration_residue R hpq _ _ _).trans (configuration_residue R hpq _ _ _).symm



end ContinuousRectangleTilings.ParticleTransportPlan


