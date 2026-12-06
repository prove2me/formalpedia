-- Prove2me | solution 1 for MW17.ClaimU.key_between
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T05:20:56.7523+00:00
-- url     : https://prove2.me/submissions/df703c25-5465-4369-809d-688c9a0b1a22

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Definitions.hex_ce.hex_9b.Def_Tile_ATAM_SingletonRoot_r3
import Definitions.hex_5d.hex_07.Def_Tile_ATAM_Transitivity_r3
import Definitions.hex_6a.hex_1e.Def_MW17_shape

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Tile.Geometry.Planar.Lattice -/

section

namespace Tile

namespace Geometry

namespace Planar

/-- A point of the common planar microgrid (plan D9: tile `(x, y)` at `(4x, 4y)`). -/
abbrev Point := ℤ × ℤ

namespace Point

/-- The coordinates of a planar tile position, read as a microgrid point at scale one. -/
def ofPosition (p : Position 2) : Point := (p 0, p 1)

@[simp] theorem ofPosition_fst (p : Position 2) : (ofPosition p).1 = p 0 := rfl

@[simp] theorem ofPosition_snd (p : Position 2) : (ofPosition p).2 = p 1 := rfl

end Point

/-- Nearest-neighbour unit step of the microgrid, written coordinatewise. -/
def UnitStep (p q : Point) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)

instance (p q : Point) : Decidable (UnitStep p q) := by
  unfold UnitStep; infer_instance

namespace UnitStep

end UnitStep

end Planar

end Geometry

end Tile

end

/- lemmas.TNPrefix -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u

@[simp] theorem mkTile_east {L : Type*} (n e s w : GluePort L) : mkTile n e s w east = e := rfl

@[simp] theorem mkTile_west {L : Type*} (n e s w : GluePort L) : mkTile n e s w west = w := rfl

@[simp] theorem mkTile_north {L : Type*} (n e s w : GluePort L) :
    mkTile n e s w north = n := rfl

@[simp] theorem mkTile_south {L : Type*} (n e s w : GluePort L) :
    mkTile n e s w south = s := rfl

@[simp] theorem east_opposite : east.opposite = west := rfl

@[simp] theorem west_opposite : west.opposite = east := rfl

@[simp] theorem north_opposite : north.opposite = south := rfl

@[simp] theorem south_opposite : south.opposite = north := rfl

@[simp] theorem east_step_zero : east.step 0 = 1 := by
  simp [east, Direction.step, AxisSign.coefficient]

@[simp] theorem east_step_one : east.step 1 = 0 := by
  simp [east, Direction.step]

@[simp] theorem west_step_zero : west.step 0 = -1 := by
  simp [west, Direction.step, AxisSign.coefficient]

@[simp] theorem west_step_one : west.step 1 = 0 := by
  simp [west, Direction.step]

@[simp] theorem north_step_zero : north.step 0 = 0 := by
  simp [north, Direction.step]

@[simp] theorem north_step_one : north.step 1 = 1 := by
  simp [north, Direction.step, AxisSign.coefficient]

@[simp] theorem south_step_zero : south.step 0 = 0 := by
  simp [south, Direction.step]

@[simp] theorem south_step_one : south.step 1 = -1 := by
  simp [south, Direction.step, AxisSign.coefficient]

/-- The four directions of the plane. -/
theorem dir_cases (e : Direction 2) : e = east ∨ e = west ∨ e = north ∨ e = south := by
  rcases e with ⟨a, s⟩
  fin_cases a <;> cases s
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Two points of the plane with equal coordinates are equal. -/
theorem pos_ext {p q : Pos} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

namespace FlippedL

variable (N : ℕ)

end FlippedL

end MW17

end

/- Lemmas.CurveKit -/

section

namespace MW17.Curve

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar

open MW17

/-- Two tile positions are lattice neighbours. -/
def Nbr (p q : MW17.Pos) : Prop := UnitStep (Point.ofPosition p) (Point.ofPosition q)

theorem nbr_iff (p q : MW17.Pos) : Nbr p q ↔
    (q 0 = p 0 + 1 ∧ q 1 = p 1) ∨ (q 0 = p 0 - 1 ∧ q 1 = p 1) ∨
      (q 0 = p 0 ∧ q 1 = p 1 + 1) ∨ (q 0 = p 0 ∧ q 1 = p 1 - 1) := by
  simp [Nbr, UnitStep, Point.ofPosition]

theorem nbr_of_interacts {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {a b : PTile Label} (h : Interacts S a b) : Nbr a.1 b.1 := by
  obtain ⟨e, he, -⟩ := h
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Position.translate_apply] at h0 h1
  rw [nbr_iff]
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
      north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega

theorem nbr_of_isPath {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {P : List (PTile Label)} (hP : IsPath S P) {i : ℕ} (hi : i + 1 < P.length) :
    Nbr (ps P i) (ps P (i + 1)) :=
  nbr_of_interacts (hP.1 i hi)

/-- A finite point sequence `f 0, …, f (n - 1)`. -/
structure Seg where
  n : ℕ
  f : ℕ → Point

namespace Seg

def Steps (A : Seg) : Prop := ∀ i, i + 1 < A.n → UnitStep (A.f i) (A.f (i + 1))

variable {A : Seg} {hs : A.Steps} {hc : 0 < A.n → UnitStep (A.f (A.n - 1)) (A.f 0)}

section cat4

variable {A B C D : Seg}

end cat4

end Seg

/-- Vertical run `(x, y0 + σ i)`, `i < n`. -/
def vert (x y0 σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x, y0 + σ * i)⟩

/-- Horizontal run `(x0 + σ i, y)`, `i < n`. -/
def horiz (x0 y σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x0 + σ * i, y)⟩

@[simp] theorem vert_n (x y0 σ : ℤ) (n : ℕ) : (vert x y0 σ n).n = n := rfl

@[simp] theorem horiz_n (x0 y σ : ℤ) (n : ℕ) : (horiz x0 y σ n).n = n := rfl

end MW17.Curve

end

/- lemmas.RepKey -/

section

namespace MW17.RepKey

open Finset

theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t; decide

theorem tele (f : ℕ → ZMod 2) (a : ℕ) : ∀ c, a ≤ c →
    ∑ j ∈ Ico a c, (f j + f (j + 1)) = f a + f c := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.sum_empty, zmod2_add_self]
  | succ c hac ih =>
    rw [Finset.sum_Ico_succ_top hac, ih]
    generalize f a = u
    generalize f c = v
    generalize f (c + 1) = w
    revert u v w
    decide

variable (X Y : ℕ → ℤ) (a b : ℕ)

/-- Unit steps. -/
def Adj (n : ℕ) : Prop := ∀ j, j < n →
  (Y (j + 1) = Y j ∧ (X (j + 1) = X j + 1 ∨ X (j + 1) = X j - 1)) ∨
  (X (j + 1) = X j ∧ (Y (j + 1) = Y j + 1 ∨ Y (j + 1) = Y j - 1))

/-- `(x, y)` is not a bridge vertex `p_k`, `a < k ≤ b`. -/
def OffV (x y : ℤ) : Prop := ∀ k, a + 1 ≤ k → k ≤ b → ¬ (X k = x ∧ Y k = y)

/-- Edge `j` is horizontal, below `y`, and its right endpoint is a bridge vertex in column `x`. -/
def Lt (x y : ℤ) (j : ℕ) : ZMod 2 :=
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j + 1 ∧ a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧
      X (j + 1) = x then 1 else 0) +
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j - 1 ∧ a + 1 ≤ j ∧ j ≤ b ∧
      X j = x then 1 else 0)

/-- Same with the left endpoint. -/
def Rt (x y : ℤ) (j : ℕ) : ZMod 2 :=
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j + 1 ∧ a + 1 ≤ j ∧ j ≤ b ∧
      X j = x then 1 else 0) +
  (if Y (j + 1) = Y j ∧ Y j < y ∧ X (j + 1) = X j - 1 ∧ a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧
      X (j + 1) = x then 1 else 0)

def fV (x y : ℤ) (e : ℕ) : ZMod 2 :=
  if a + 1 ≤ e ∧ e ≤ b ∧ X e = x ∧ Y e < y then 1 else 0

def L (x y : ℤ) : ZMod 2 := ∑ j ∈ Ico a (b + 1), Lt X Y a b x y j

def R (x y : ℤ) : ZMod 2 := ∑ j ∈ Ico a (b + 1), Rt X Y a b x y j

def cl (x : ℤ) : ZMod 2 :=
  if (X a + X (a + 1) < 2 * x ∧ 2 * x < X b + X (b + 1)) ∨
      (X b + X (b + 1) < 2 * x ∧ 2 * x < X a + X (a + 1)) then 1 else 0

def G (x y : ℤ) : ZMod 2 := L X Y a b x y + cl X a b x

theorem LR_term (n : ℕ) (hadj : Adj X Y n) (hbn : b < n)
    (ha : Y (a + 1) = Y a) (hb : Y (b + 1) = Y b) (x y : ℤ) (hq : OffV X Y a b x y)
    (j : ℕ) (hj : j ∈ Ico a (b + 1)) :
    Lt X Y a b x y j + Rt X Y a b x y j = fV X Y a b x y j + fV X Y a b x y (j + 1) := by
  rw [Finset.mem_Ico] at hj
  have h1 := hadj j (by omega)
  have hq1 : ¬ (a + 1 ≤ j ∧ j ≤ b ∧ X j = x ∧ Y j = y) :=
    fun h => hq j h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  have hq2 : ¬ (a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧ X (j + 1) = x ∧ Y (j + 1) = y) :=
    fun h => hq (j + 1) h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  unfold Lt Rt fV
  rcases h1 with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have e : (X (j + 1) = X j - 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, add_zero]
    clear hq hq1 hq2 hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (X (j + 1) = X j + 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, zero_add]
    clear hq hq1 hq2 hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    have hja : j ≠ a := fun h => by rw [h] at hy; omega
    have hjb : j ≠ b := fun h => by rw [h] at hy; omega
    simp only [e, false_and, ↓reduceIte, add_zero]
    clear hq hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    have hja : j ≠ a := fun h => by rw [h] at hy; omega
    have hjb : j ≠ b := fun h => by rw [h] at hy; omega
    simp only [e, false_and, ↓reduceIte, add_zero]
    clear hq hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)

theorem L_eq_R (n : ℕ) (hadj : Adj X Y n) (hbn : b < n) (hab : a < b)
    (ha : Y (a + 1) = Y a) (hb : Y (b + 1) = Y b) (x y : ℤ) (hq : OffV X Y a b x y) :
    L X Y a b x y = R X Y a b x y := by
  have hsum : L X Y a b x y + R X Y a b x y = 0 := by
    unfold L R
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j hj => LR_term X Y a b n hadj hbn ha hb x y hq j hj),
      tele (fV X Y a b x y) a (b + 1) (by omega)]
    unfold fV
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  calc L X Y a b x y = L X Y a b x y + (L X Y a b x y + R X Y a b x y) := by
        rw [hsum, add_zero]
    _ = R X Y a b x y := by rw [← add_assoc, zmod2_add_self, zero_add]

theorem hor_term (n : ℕ) (hadj : Adj X Y n) (hbn : b < n) (hab : a < b) (x y : ℤ)
    (j : ℕ) (hj : j ∈ Ico a (b + 1)) :
    Lt X Y a b (x + 1) y j + Rt X Y a b x y j =
      (if j = a then
        (if Y (j + 1) = Y j ∧ X j + X (j + 1) = 2 * x + 1 ∧ Y j < y then 1 else 0) else 0) +
      (if j = b then
        (if Y (j + 1) = Y j ∧ X j + X (j + 1) = 2 * x + 1 ∧ Y j < y then 1 else 0) else 0) := by
  rw [Finset.mem_Ico] at hj
  have h1 := hadj j (by omega)
  unfold Lt Rt
  rcases h1 with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have e : (X (j + 1) = X j - 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, add_zero]
    clear hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (X (j + 1) = X j + 1) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, and_false, ↓reduceIte, zero_add]
    clear hadj
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, ↓reduceIte, add_zero]
    split_ifs <;> rfl
  · have e : (Y (j + 1) = Y j) ↔ False := iff_false_intro (by omega)
    simp only [e, false_and, ↓reduceIte, add_zero]
    split_ifs <;> rfl

theorem G_hor (n : ℕ) (hadj : Adj X Y n) (hbn : b < n) (hab : a < b)
    (ha : Y (a + 1) = Y a) (hb : Y (b + 1) = Y b)
    (x y : ℤ) (hq : OffV X Y a b x y) :
    G X Y a b (x + 1) y = G X Y a b x y +
      ((if X a + X (a + 1) = 2 * x + 1 ∧ y ≤ Y a then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 ∧ y ≤ Y b then 1 else 0)) := by
  have h1 : L X Y a b (x + 1) y + R X Y a b x y =
      (if Y (a + 1) = Y a ∧ X a + X (a + 1) = 2 * x + 1 ∧ Y a < y then 1 else 0) +
      (if Y (b + 1) = Y b ∧ X b + X (b + 1) = 2 * x + 1 ∧ Y b < y then 1 else 0) := by
    unfold L R
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j hj => hor_term X Y a b n hadj hbn hab x y j hj),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_Ico.2 ⟨le_refl a, by omega⟩),
      if_pos (Finset.mem_Ico.2 ⟨by omega, by omega⟩)]
  have h2 := L_eq_R X Y a b n hadj hbn hab ha hb x y hq
  have hpa := hadj a (by omega)
  have hpb := hadj b hbn
  have h3 : cl X a b (x + 1) + cl X a b x =
      (if X a + X (a + 1) = 2 * x + 1 then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 then 1 else 0) := by
    unfold cl
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  have h4 : (if Y (a + 1) = Y a ∧ X a + X (a + 1) = 2 * x + 1 ∧ Y a < y then (1 : ZMod 2)
        else 0) +
      (if Y (b + 1) = Y b ∧ X b + X (b + 1) = 2 * x + 1 ∧ Y b < y then 1 else 0) +
      ((if X a + X (a + 1) = 2 * x + 1 then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 then 1 else 0)) =
      (if X a + X (a + 1) = 2 * x + 1 ∧ y ≤ Y a then 1 else 0) +
      (if X b + X (b + 1) = 2 * x + 1 ∧ y ≤ Y b then 1 else 0) := by
    split_ifs <;> first | rfl | decide | (exfalso; omega)
  unfold G
  rw [← h4, ← h1, ← h3, h2]
  generalize L X Y a b (x + 1) y = u
  generalize R X Y a b x y = v
  generalize cl X a b (x + 1) = c1
  generalize cl X a b x = c0
  revert u v c1 c0
  decide

theorem L_vert (x y : ℤ) (hq : OffV X Y a b x y) :
    L X Y a b x (y + 1) = L X Y a b x y := by
  unfold L
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hq1 : ¬ (a + 1 ≤ j ∧ j ≤ b ∧ X j = x ∧ Y j = y) :=
    fun h => hq j h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  have hq2 : ¬ (a + 1 ≤ j + 1 ∧ j + 1 ≤ b ∧ X (j + 1) = x ∧ Y (j + 1) = y) :=
    fun h => hq (j + 1) h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩
  unfold Lt
  split_ifs <;> first | rfl | decide | (exfalso; omega)

theorem G_vert (x y : ℤ) (hq : OffV X Y a b x y) :
    G X Y a b x (y + 1) = G X Y a b x y := by
  unfold G
  rw [L_vert X Y a b x y hq]

/-- South-visible horizontal edge (`MW17.Visible` in coordinates). -/
def Vis (n j : ℕ) : Prop :=
  j < n ∧ Y (j + 1) = Y j ∧ ∀ k, k < n → k ≠ j →
    ¬ (X k + X (k + 1) = X j + X (j + 1) ∧ Y k + Y (k + 1) ≤ Y j + Y (j + 1))

/-- **KEY.** Of two south-visible horizontal edges in different columns, the later one points
away from the earlier one. -/
theorem key (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (htop : ∀ k, k < n → Y k < Y n)
    (hab : a < b) (hva : Vis X Y n a) (hvb : Vis X Y n b)
    (hcol : X a + X (a + 1) ≠ X b + X (b + 1)) :
    0 < (X (b + 1) - X b) * ((X b + X (b + 1)) - (X a + X (a + 1))) := by
  obtain ⟨hbn, hb, hvb'⟩ := hvb
  obtain ⟨han, ha, hva'⟩ := hva
  by_contra hneg
  have offV : ∀ j, b < j → j ≤ n → OffV X Y a b (X j) (Y j) := by
    intro j hj hjn k hk1 hk2 hk
    have := hinj k j (by omega) hjn hk.1 hk.2
    omega
  have step : ∀ j, b < j → j < n →
      G X Y a b (X (j + 1)) (Y (j + 1)) = G X Y a b (X j) (Y j) := by
    intro j hj hjn
    rcases hadj j hjn with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
    · have hA : ¬ (X a + X (a + 1) = 2 * X j + 1 ∧ Y j ≤ Y a) := by
        rintro ⟨h1, h2⟩
        exact hva' j hjn (by omega) ⟨by omega, by omega⟩
      have hB : ¬ (X b + X (b + 1) = 2 * X j + 1 ∧ Y j ≤ Y b) := by
        rintro ⟨h1, h2⟩
        exact hvb' j hjn (by omega) ⟨by omega, by omega⟩
      rw [hx, hy, G_hor X Y a b n hadj hbn hab ha hb (X j) (Y j) (offV j hj hjn.le),
        if_neg hA, if_neg hB, add_zero, add_zero]
    · have hA : ¬ (X a + X (a + 1) = 2 * X (j + 1) + 1 ∧ Y (j + 1) ≤ Y a) := by
        rintro ⟨h1, h2⟩
        exact hva' j hjn (by omega) ⟨by omega, by omega⟩
      have hB : ¬ (X b + X (b + 1) = 2 * X (j + 1) + 1 ∧ Y (j + 1) ≤ Y b) := by
        rintro ⟨h1, h2⟩
        exact hvb' j hjn (by omega) ⟨by omega, by omega⟩
      have e1 : X j = X (j + 1) + 1 := by omega
      rw [e1, ← hy, G_hor X Y a b n hadj hbn hab ha hb (X (j + 1)) (Y (j + 1))
        (offV (j + 1) (by omega) (by omega)), if_neg hA, if_neg hB, add_zero, add_zero]
    · rw [hx, hy, G_vert X Y a b (X j) (Y j) (offV j hj hjn.le)]
    · have h' := offV (j + 1) (by omega) (by omega)
      rw [hx] at h'
      rw [hx, show Y j = Y (j + 1) + 1 by omega, G_vert X Y a b (X j) (Y (j + 1)) h']
  have chain : ∀ t, b + 1 + t ≤ n →
      G X Y a b (X (b + 1 + t)) (Y (b + 1 + t)) = G X Y a b (X (b + 1)) (Y (b + 1)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      rw [show b + 1 + (t + 1) = (b + 1 + t) + 1 by omega,
        step (b + 1 + t) (by omega) (by omega), ih (by omega)]
  have hGn : G X Y a b (X n) (Y n) = G X Y a b (X (b + 1)) (Y (b + 1)) := by
    have h := chain (n - (b + 1)) (by omega)
    rwa [show b + 1 + (n - (b + 1)) = n by omega] at h
  have bound : ∀ k, k ≤ n → X k ≤ X 0 + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      have h1 := hadj k (by omega)
      have h2 := ih (by omega)
      omega
  have row : ∀ t : ℕ, G X Y a b (X n + t) (Y n) = G X Y a b (X n) (Y n) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hoff : OffV X Y a b (X n + t) (Y n) := by
        intro k hk1 hk2 hk
        have := htop k (by omega)
        omega
      have hA : ¬ (X a + X (a + 1) = 2 * (X n + t) + 1 ∧ Y n ≤ Y a) := by
        have := htop a (by omega); omega
      have hB : ¬ (X b + X (b + 1) = 2 * (X n + t) + 1 ∧ Y n ≤ Y b) := by
        have := htop b hbn; omega
      rw [show X n + ((t + 1 : ℕ) : ℤ) = (X n + t) + 1 by omega,
        G_hor X Y a b n hadj hbn hab ha hb (X n + t) (Y n) hoff, if_neg hA, if_neg hB,
        add_zero, add_zero, ih]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, X 0 + b + 2 ≤ X n + t :=
    ⟨(X 0 + b + 2 - X n).toNat, by have := Int.self_le_toNat (X 0 + b + 2 - X n); omega⟩
  have top0 : G X Y a b (X n) (Y n) = 0 := by
    rw [← row t]
    have hL : L X Y a b (X n + t) (Y n) = 0 := by
      unfold L
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h1 := bound j (by omega)
      have h2 := bound (j + 1) (by omega)
      unfold Lt
      split_ifs <;> first | rfl | decide | (exfalso; omega)
    have hcl : cl X a b (X n + t) = 0 := by
      have h1 := bound a (by omega)
      have h2 := bound (a + 1) (by omega)
      have h3 := bound b (by omega)
      have h4 := bound (b + 1) (by omega)
      unfold cl
      split_ifs <;> first | rfl | (exfalso; omega)
    unfold G
    rw [hL, hcl, add_zero]
  have bot1 : G X Y a b (X (b + 1)) (Y (b + 1)) = 1 := by
    have hpa := hadj a han
    rcases hadj b hbn with ⟨_, hx | hx⟩ | ⟨hx, hy | hy⟩
    · have hlt : X b + X (b + 1) < X a + X (a + 1) := by
        by_contra hc
        apply hneg
        rw [show X (b + 1) - X b = 1 by omega, one_mul]
        omega
      have hL : L X Y a b (X (b + 1)) (Y (b + 1)) = 0 := by
        unfold L
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_Ico] at hj
        rcases eq_or_ne j b with rfl | hjb
        · unfold Lt
          split_ifs <;> first | rfl | decide | (exfalso; omega)
        · have hv := hvb' j (by omega) hjb
          unfold Lt
          split_ifs <;> first | rfl | decide | (exfalso; exact hv ⟨by omega, by omega⟩)
      have hcl : cl X a b (X (b + 1)) = 1 := by
        unfold cl
        rw [if_pos (Or.inr ⟨by omega, by omega⟩)]
      unfold G
      rw [hL, hcl, zero_add]
    · have hgt : X a + X (a + 1) < X b + X (b + 1) := by
        by_contra hc
        apply hneg
        rw [show X (b + 1) - X b = -1 by omega, neg_one_mul]
        omega
      have hR : R X Y a b (X (b + 1)) (Y (b + 1)) = 0 := by
        unfold R
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_Ico] at hj
        rcases eq_or_ne j b with rfl | hjb
        · unfold Rt
          split_ifs <;> first | rfl | decide | (exfalso; omega)
        · have hv := hvb' j (by omega) hjb
          unfold Rt
          split_ifs <;> first | rfl | decide | (exfalso; exact hv ⟨by omega, by omega⟩)
      have hLR := L_eq_R X Y a b n hadj hbn hab ha hb (X (b + 1)) (Y (b + 1))
        (offV (b + 1) (by omega) (by omega))
      have hcl : cl X a b (X (b + 1)) = 1 := by
        unfold cl
        rw [if_pos (Or.inl ⟨by omega, by omega⟩)]
      unfold G
      rw [hLR, hR, hcl, zero_add]
    · exfalso; omega
    · exfalso; omega
  rw [hGn, bot1] at top0
  exact absurd top0 (by decide)

/-- Edge `j` crosses the doubled column `c2`. -/
def Cross (n : ℕ) (c2 : ℤ) (j : ℕ) : Prop := j < n ∧ X j + X (j + 1) = c2

/-- Edge `j` is a lowest crossing of the doubled column `c2`. -/
def Lowest (n : ℕ) (c2 : ℤ) (j : ℕ) : Prop :=
  Cross X n c2 j ∧ ∀ k, Cross X n c2 k → Y j + Y (j + 1) ≤ Y k + Y (k + 1)

theorem lowest_vis (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (c : ℤ) (j : ℕ) (hj : Lowest X Y n (2 * c + 1) j) : Vis X Y n j := by
  obtain ⟨⟨hjn, hjx⟩, hmin⟩ := hj
  have hjh := hadj j hjn
  have hy : Y (j + 1) = Y j := by
    rcases hjh with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; omega
  refine ⟨hjn, hy, fun k hk hkj hc => ?_⟩
  obtain ⟨h1, h2⟩ := hc
  have h3 := hmin k ⟨hk, h1.trans hjx⟩
  have hkh := hadj k hk
  have hky : Y (k + 1) = Y k := by
    rcases hkh with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; omega
  have hYk : Y k = Y j := by omega
  by_cases hxe : X k = X j
  · exact hkj (hinj k j (by omega) (by omega) hxe hYk)
  · have e1 : X k = X (j + 1) := by omega
    have e2 : X (k + 1) = X j := by omega
    have k1 := hinj k (j + 1) (by omega) (by omega) e1 (by omega)
    have k2 := hinj (k + 1) j (by omega) (by omega) e2 (by omega)
    omega

theorem dir_pm (n : ℕ) (hadj : Adj X Y n) (j : ℕ) (hj : Vis X Y n j) :
    X (j + 1) - X j = 1 ∨ X (j + 1) - X j = -1 := by
  rcases hadj j hj.1 with ⟨_, h | h⟩ | ⟨_, h | h⟩
  · left; omega
  · right; omega
  · exfalso; have := hj.2.1; omega
  · exfalso; have := hj.2.1; omega

/-- A visible edge strictly beyond `v` in `v`'s direction comes later and points the same way. -/
theorem after_visible (n : ℕ) (hadj : Adj X Y n)
    (hinj : ∀ i j, i ≤ n → j ≤ n → X i = X j → Y i = Y j → i = j)
    (htop : ∀ k, k < n → Y k < Y n) (v f : ℕ) (hv : Vis X Y n v) (hf : Vis X Y n f)
    (hcol : 0 < (X (v + 1) - X v) * ((X f + X (f + 1)) - (X v + X (v + 1)))) :
    v < f ∧ X (f + 1) - X f = X (v + 1) - X v := by
  have hne : X f + X (f + 1) ≠ X v + X (v + 1) := by
    intro h; rw [h, sub_self, mul_zero] at hcol; exact lt_irrefl 0 hcol
  have hdv := dir_pm X Y n hadj v hv
  have hdf := dir_pm X Y n hadj f hf
  rcases lt_trichotomy f v with hlt | heq | hgt
  · exfalso
    have hk := key X Y f v n hadj hinj htop hlt hf hv hne
    rcases hdv with h | h <;> rw [h] at hk hcol <;> linarith
  · exfalso; subst heq; exact hne rfl
  · have hk := key X Y v f n hadj hinj htop hgt hv hf (Ne.symm hne)
    refine ⟨hgt, ?_⟩
    rcases hdv with h | h <;> rcases hdf with h' | h' <;> rw [h] at hcol <;> rw [h'] at hk <;>
      first | exact h'.trans h.symm | (exfalso; linarith)

end MW17.RepKey

end

/- Lemmas.ClaimU -/

section

namespace MW17.ClaimU

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar

open MW17 MW17.Curve MW17.Curve.Seg

variable {c : ℕ → MW17.Pos} {len p1 k : ℕ} {σ Xl Yl Xk Yk M : ℤ} {nU nD nB : ℕ}

section List

variable {Label : Type*} [DecidableEq Label]

end List

section Profile

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem exists_visibleGlueOn {P : List (PTile Label)} {X : ℤ} {j0 : ℕ}
    (hj0 : j0 + 1 < P.length) (hx : mid2 P j0 0 = X) : ∃ g, VisibleGlueOn P X g := by
  classical
  have hs : ((Finset.range (P.length - 1)).filter (fun j => mid2 P j 0 = X)).Nonempty :=
    ⟨j0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hx⟩⟩
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image _ (fun j => mid2 P j 1) hs
  rw [Finset.mem_filter, Finset.mem_range] at hg
  refine ⟨g, show g + 1 < P.length by omega, hg.2, fun j hj _ hjx => not_lt.2 ?_⟩
  have hj' : j + 1 < P.length := hj
  exact hmin j (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hjx⟩)

theorem cross_up {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) (c : ℤ)
    (a : ℕ) (ha : ps P a 0 ≤ c) (b : ℕ) (hab : a ≤ b) (hb : b < P.length)
    (hc : c < ps P b 0) : ∃ j, a ≤ j ∧ j < b ∧ mid2 P j 0 = 2 * c + 1 := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    by_cases h : ps P b 0 ≤ c
    · refine ⟨b, hab, by omega, ?_⟩
      have := (nbr_iff _ _).1 (nbr_of_isPath hP (i := b) hb)
      show ps P b 0 + ps P (b + 1) 0 = 2 * c + 1
      omega
    · obtain ⟨j, h1, h2, h3⟩ := ih (by omega) (by omega)
      exact ⟨j, h1, by omega, h3⟩

theorem cross_down {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) (c : ℤ)
    (a : ℕ) (ha : c + 1 ≤ ps P a 0) (b : ℕ) (hab : a ≤ b) (hb : b < P.length)
    (hc : ps P b 0 ≤ c) : ∃ j, a ≤ j ∧ j < b ∧ mid2 P j 0 = 2 * c + 1 := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    by_cases h : c + 1 ≤ ps P b 0
    · refine ⟨b, hab, by omega, ?_⟩
      have := (nbr_iff _ _).1 (nbr_of_isPath hP (i := b) hb)
      show ps P b 0 + ps P (b + 1) 0 = 2 * c + 1
      omega
    · obtain ⟨j, h1, h2, h3⟩ := ih (by omega) (by omega)
      exact ⟨j, h1, by omega, h3⟩

theorem adj_of_isPath {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) :
    RepKey.Adj (fun i => ps P i 0) (fun i => ps P i 1) (P.length - 1) := by
  intro j hj
  have := (nbr_iff _ _).1 (nbr_of_isPath hP (i := j) (by omega))
  dsimp only
  omega

theorem inj_of_isPath {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (hn : 0 < P.length) : ∀ i j, i ≤ P.length - 1 → j ≤ P.length - 1 →
      ps P i 0 = ps P j 0 → ps P i 1 = ps P j 1 → i = j :=
  fun i j hi hj h0 h1 => hP.2 i j (by omega) (by omega) (pos_ext h0 h1)

theorem vis_of_glueOn {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    {x2 : ℤ} {j : ℕ} (hx : x2 % 2 = 1) (h : VisibleGlueOn P x2 j) :
    RepKey.Vis (fun i => ps P i 0) (fun i => ps P i 1) (P.length - 1) j := by
  have hj : j + 1 < P.length := h.1
  obtain ⟨c, hc⟩ : ∃ c, x2 = 2 * c + 1 := ⟨(x2 - 1) / 2, by omega⟩
  subst hc
  refine RepKey.lowest_vis _ _ _ (adj_of_isPath hP) (inj_of_isPath hP (by omega)) c j
    ⟨⟨by omega, h.2.1⟩, ?_⟩
  rintro k ⟨hk, hkx⟩
  by_cases hkj : k = j
  · subst hkj; exact le_rfl
  · exact not_lt.1 (h.2.2 k (show k + 1 < P.length by omega) hkj hkx)

omit [DecidableEq Label] in
theorem vis_of_visible {P : List (PTile Label)} {k : ℕ} (h : Visible P k) :
    RepKey.Vis (fun i => ps P i 0) (fun i => ps P i 1) (P.length - 1) k := by
  have hk : k + 1 < P.length := h.1
  exact ⟨by omega, h.2.1, fun j hj hne => h.2.2 j (show j + 1 < P.length by omega) hne⟩

theorem sgn_mul {σ a : ℤ} (h : σ = 1 ∨ σ = -1) :
    0 < σ * a ↔ (σ = 1 ∧ 0 < a) ∨ (σ = -1 ∧ a < 0) := by
  rcases h with rfl | rfl <;> constructor <;> intro h' <;> omega

/-- KEY^ε, order part: glue `k` comes after `g_l` and points the same way. -/
theorem key_order {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (htop : ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1)
    {p1 k : ℕ} {x2 : ℤ} (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn P x2 p1) (hk : Visible P k)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2)) :
    p1 < k ∧ ps P (k + 1) 0 - ps P k 0 = ps P (p1 + 1) 0 - ps P p1 0 := by
  have hn : p1 + 1 < P.length := hl.1
  have hl0 : ps P p1 0 + ps P (p1 + 1) 0 = x2 := hl.2.1
  have htop' : ∀ i, i < P.length - 1 → ps P i 1 < ps P (P.length - 1) 1 :=
    fun i hi => htop i (by omega)
  have := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _ (adj_of_isPath hP)
    (inj_of_isPath hP (by omega)) htop' p1 k (vis_of_glueOn hP hx2 hl) (vis_of_visible hk)
    (by
      show 0 < (ps P (p1 + 1) 0 - ps P p1 0) *
        ((ps P k 0 + ps P (k + 1) 0) - (ps P p1 0 + ps P (p1 + 1) 0))
      rw [hl0]; exact hbeyond)
  exact this

/-- KEY^ε, between part: on an odd line strictly between `l` and the line of glue `k`, `P` has
a lowest glue, and its index lies in `(p1, k)`. -/
theorem key_between_proof {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (htop : ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1)
    {p1 k : ℕ} {x2 X : ℤ} (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn P x2 p1) (hk : Visible P k)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0)) :
    ∃ g, VisibleGlueOn P X g ∧ p1 < g ∧ g < k := by
  have hn : p1 + 1 < P.length := hl.1
  have hkn : k + 1 < P.length := hk.1
  have hl0 : ps P p1 0 + ps P (p1 + 1) 0 = x2 := hl.2.1
  have htop' : ∀ i, i < P.length - 1 → ps P i 1 < ps P (P.length - 1) 1 :=
    fun i hi => htop i (by omega)
  obtain ⟨hpk, hdk⟩ := key_order hP htop hx2 hl hk hbeyond
  have hk0 : mid2 P k 0 = ps P k 0 + ps P (k + 1) 0 := rfl
  rw [hk0] at hbeyond hX1 hX2
  have hd1 := RepKey.dir_pm (fun i => ps P i 0) (fun i => ps P i 1) _ (adj_of_isPath hP) p1
    (vis_of_glueOn hP hx2 hl)
  dsimp only at hd1
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = ps P (p1 + 1) 0 - ps P p1 0 := ⟨_, rfl⟩
  rw [← hσdef] at hd1 hdk hbeyond
  have hb' := (sgn_mul hd1).1 hbeyond
  obtain ⟨j0, -, hj0k, hj0x⟩ : ∃ j, p1 + 1 ≤ j ∧ j < k ∧ mid2 P j 0 = X := by
    obtain ⟨c, hc⟩ : ∃ c, X = 2 * c + 1 := ⟨(X - 1) / 2, by omega⟩
    rw [hc]
    rcases hd1 with hd | hd
    · exact cross_up hP c (p1 + 1) (by omega) k (by omega) (by omega) (by omega)
    · exact cross_down hP c (p1 + 1) (by omega) k (by omega) (by omega) (by omega)
  obtain ⟨g, hg⟩ := exists_visibleGlueOn (P := P) (j0 := j0) (by omega) hj0x
  have hg0 : ps P g 0 + ps P (g + 1) 0 = X := hg.2.1
  have hvg := vis_of_glueOn hP hXo hg
  obtain ⟨hpg, hdg⟩ := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _
    (adj_of_isPath hP) (inj_of_isPath hP (by omega)) htop' p1 g (vis_of_glueOn hP hx2 hl) hvg
    (by
      show 0 < (ps P (p1 + 1) 0 - ps P p1 0) *
        ((ps P g 0 + ps P (g + 1) 0) - (ps P p1 0 + ps P (p1 + 1) 0))
      rw [← hσdef, hl0, hg0]
      exact (sgn_mul hd1).2 (by omega))
  rw [← hσdef] at hdg
  obtain ⟨hgk, -⟩ := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _
    (adj_of_isPath hP) (inj_of_isPath hP (by omega)) htop' g k hvg (vis_of_visible hk)
    (by
      show 0 < (ps P (g + 1) 0 - ps P g 0) *
        ((ps P k 0 + ps P (k + 1) 0) - (ps P g 0 + ps P (g + 1) 0))
      rw [hdg, hg0]
      exact (sgn_mul hd1).2 (by omega))
  exact ⟨g, hg, hpg, hgk⟩

end Profile

end MW17.ClaimU

end

section
universe u
open MW17 MW17.ClaimU Tile Tile.ATAM MW17 in
theorem solution :
    ∀ {Label : Type u} [DecidableEq Label] {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P)
    (htop : ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1)
    {p1 k : ℕ} {x2 X : ℤ} (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn P x2 p1) (hk : Visible P k)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0)),
    ∃ g, VisibleGlueOn P X g ∧ p1 < g ∧ g < k :=
  @MW17.ClaimU.key_between_proof
end
