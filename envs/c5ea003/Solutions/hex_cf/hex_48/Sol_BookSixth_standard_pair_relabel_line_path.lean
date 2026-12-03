-- Prove2me | solution 1 for BookSixth.standard_pair_relabel_line_path
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:01:33.723961+00:00
-- url     : https://prove2.me/submissions/e4c29411-94dd-4cd7-8e88-2f658567a4c5

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 800000

private noncomputable def intervalWarp (a b c d x : ℝ) : ℝ :=
  (x - a) + c + ((d - c) / (b - a) - 1) * min (b - a) (max 0 (x - a))

private lemma intervalWarp_left {a b c d x : ℝ} (hab : a < b) (hx : x ≤ a) :
    intervalWarp a b c d x = x - a + c := by
  unfold intervalWarp
  rw [max_eq_left (sub_nonpos.mpr hx), min_eq_right (sub_nonneg.mpr hab.le)]
  simp

private lemma intervalWarp_middle {a b c d x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    intervalWarp a b c d x = c + (x - a) * ((d - c) / (b - a)) := by
  unfold intervalWarp
  rw [max_eq_right (sub_nonneg.mpr hax), min_eq_right (sub_le_sub_right hxb a)]
  ring

private lemma intervalWarp_right {a b c d x : ℝ} (hab : a < b) (hx : b ≤ x) :
    intervalWarp a b c d x = x - b + d := by
  unfold intervalWarp
  rw [max_eq_right (sub_nonneg.mpr (hab.le.trans hx)),
    min_eq_left (sub_le_sub_right hx a)]
  field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring

private lemma intervalWarp_middle_bounds {a b c d x : ℝ}
    (hab : a < b) (hcd : c < d) (hax : a ≤ x) (hxb : x ≤ b) :
    c ≤ intervalWarp a b c d x ∧ intervalWarp a b c d x ≤ d := by
  rw [intervalWarp_middle hax hxb]
  have hs : 0 ≤ (d - c) / (b - a) :=
    le_of_lt (div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab))
  have htop : (b - a) * ((d - c) / (b - a)) = d - c := by
    field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hax) hs]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxb) hs]

private lemma intervalWarp_inverse {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (x : ℝ) :
    intervalWarp c d a b (intervalWarp a b c d x) = x := by
  by_cases hleft : x ≤ a
  · have hy : intervalWarp a b c d x ≤ c := by
      rw [intervalWarp_left hab hleft]
      linarith
    rw [intervalWarp_left hcd hy, intervalWarp_left hab hleft]
    ring
  · by_cases hright : b ≤ x
    · have hy : d ≤ intervalWarp a b c d x := by
        rw [intervalWarp_right hab hright]
        linarith
      rw [intervalWarp_right hcd hy, intervalWarp_right hab hright]
      ring
    · have hax : a ≤ x := le_of_lt (lt_of_not_ge hleft)
      have hxb : x ≤ b := le_of_lt (lt_of_not_ge hright)
      obtain ⟨hyc, hyd⟩ := intervalWarp_middle_bounds hab hcd hax hxb
      rw [intervalWarp_middle hyc hyd, intervalWarp_middle hax hxb]
      field_simp [ne_of_gt (sub_pos.mpr hab), ne_of_gt (sub_pos.mpr hcd)] <;> ring

private lemma intervalWarp_self {a b : ℝ} (hab : a < b) (x : ℝ) :
    intervalWarp a b a b x = x := by
  unfold intervalWarp
  rw [div_self (ne_of_gt (sub_pos.mpr hab))]
  ring

private lemma continuous_intervalWarp {X : Type*} [TopologicalSpace X]
    {a b c d x : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (hx : Continuous x) (hne : ∀ y, b y - a y ≠ 0) :
    Continuous (fun y => intervalWarp (a y) (b y) (c y) (d y) (x y)) := by
  unfold intervalWarp
  exact ((hx.sub ha).add hc).add
    ((((hd.sub hc).div (hb.sub ha) hne).sub continuous_const).mul
      ((hb.sub ha).min (continuous_const.max (hx.sub ha))))

private noncomputable def intervalWarpHomeomorph (a b c d : ℝ)
    (hab : a < b) (hcd : c < d) : ℝ ≃ₜ ℝ where
  toFun := intervalWarp a b c d
  invFun := intervalWarp c d a b
  left_inv := intervalWarp_inverse hab hcd
  right_inv := intervalWarp_inverse hcd hab
  continuous_toFun := continuous_intervalWarp continuous_const continuous_const
    continuous_const continuous_const continuous_id (fun _ => ne_of_gt (sub_pos.mpr hab))
  continuous_invFun := continuous_intervalWarp continuous_const continuous_const
    continuous_const continuous_const continuous_id (fun _ => ne_of_gt (sub_pos.mpr hcd))

theorem solution {i j : ℕ} (hij : i < j) :
    ∃ F : ℝ → (ℝ ≃ₜ ℝ),
      Continuous (fun p : ℝ × ℝ => (F p.1) p.2) ∧
      Continuous (fun p : ℝ × ℝ => (F p.1).symm p.2) ∧
      (∀ x, F 0 x = x) ∧
      (∀ t s, F t (3 * (i : ℝ) + Real.cos s) =
        3 * (i : ℝ) * (1 - max 0 (min t 1)) + Real.cos s) ∧
      (∀ t s, F t (3 * (j : ℝ) + Real.cos s) =
        3 * (j : ℝ) * (1 - max 0 (min t 1)) + 3 * max 0 (min t 1) + Real.cos s) := by
  let τ : ℝ → ℝ := fun t => max 0 (min t 1)
  have hτ₁ (t : ℝ) : τ t ≤ 1 := by
    exact max_le (by norm_num) (min_le_right t 1)
  have hτ : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  let a : ℝ := 3 * (i : ℝ) + 1
  let b : ℝ := 3 * (j : ℝ) - 1
  let c : ℝ → ℝ := fun t => 3 * (i : ℝ) * (1 - τ t) + 1
  let d : ℝ → ℝ := fun t => 3 * (j : ℝ) * (1 - τ t) + 3 * τ t - 1
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by
    have h : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hij)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hab : a < b := by
    dsimp [a, b]
    linarith
  have hcd (t : ℝ) : c t < d t := by
    have hp : 0 ≤ ((j : ℝ) - (i : ℝ) - 1) * (1 - τ t) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr (hτ₁ t))
    dsimp [c, d]
    nlinarith
  have hc : Continuous c :=
    (continuous_const.mul (continuous_const.sub hτ)).add continuous_const
  have hd : Continuous d :=
    ((continuous_const.mul (continuous_const.sub hτ)).add
      (continuous_const.mul hτ)).sub continuous_const
  let F : ℝ → (ℝ ≃ₜ ℝ) := fun t => intervalWarpHomeomorph a b (c t) (d t) hab (hcd t)
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun p : ℝ × ℝ => intervalWarp a b (c p.1) (d p.1) p.2)
    exact continuous_intervalWarp continuous_const continuous_const
      (hc.comp continuous_fst) (hd.comp continuous_fst) continuous_snd
      (fun _ => ne_of_gt (sub_pos.mpr hab))
  · change Continuous (fun p : ℝ × ℝ => intervalWarp (c p.1) (d p.1) a b p.2)
    exact continuous_intervalWarp (hc.comp continuous_fst) (hd.comp continuous_fst)
      continuous_const continuous_const continuous_snd
      (fun p => ne_of_gt (sub_pos.mpr (hcd p.1)))
  · intro x
    change intervalWarp a b (c 0) (d 0) x = x
    have hc0 : c 0 = a := by simp [c, a, τ]
    have hd0 : d 0 = b := by simp [d, b, τ]
    rw [hc0, hd0]
    exact intervalWarp_self hab x
  · intro t s
    change intervalWarp a b (c t) (d t) (3 * (i : ℝ) + Real.cos s) = _
    have hx : 3 * (i : ℝ) + Real.cos s ≤ a := by
      dsimp [a]
      linarith [Real.cos_le_one s]
    rw [intervalWarp_left hab hx]
    dsimp [a, c, τ]
    ring
  · intro t s
    change intervalWarp a b (c t) (d t) (3 * (j : ℝ) + Real.cos s) = _
    have hx : b ≤ 3 * (j : ℝ) + Real.cos s := by
      dsimp [b]
      linarith [Real.neg_one_le_cos s]
    rw [intervalWarp_right hab hx]
    dsimp [b, d, τ]
    ring
