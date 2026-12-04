-- Prove2me | Definitions.hex_9b.hex_ce.Def_MetricVoting_CameraReady_Upper_Comparison
-- name    : MetricVoting_CameraReady_Upper_Comparison
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:31:55.985503+00:00
-- url     : https://prove2.me/theorems/9bce3f76-911e-5e1c-ac2c-69cfb73ae771
-- title:
--   Comparison of normalized weighted averages
-- statement:
--   Bounds changes in normalized weighted averages and relates event-probability bounds to excess mass.

import Definitions.hex_71.hex_af.Def_MetricVoting_CameraReady_Statements

set_option autoImplicit false

namespace MetricVoting.Proposed

open scoped BigOperators

noncomputable section

universe w

variable {L : Type w} [Fintype L]

def normalizedWeightedAverage (w h : L → ℝ) : ℝ :=
  (∑ l, w l * h l) / ∑ l, w l

theorem normalizedWeightedAverage_le {w w' h : L → ℝ} {E : ℝ}
    (hE : 1 ≤ E) (_hw : ∀ l, 0 ≤ w l) (hw' : ∀ l, 0 ≤ w' l)
    (hZ : 0 < ∑ l, w l) (hZ' : 0 < ∑ l, w' l)
    (hh : ∀ l, 0 ≤ h l ∧ h l ≤ 1)
    (hcmp : ∀ l, w l ≤ E * w' l + (E - 1))
    (hcmp' : ∀ l, w' l ≤ E * w l + (E - 1)) :
    normalizedWeightedAverage w h ≤ E ^ 2 * normalizedWeightedAverage w' h +
      (Fintype.card L : ℝ) * (E ^ 2 - 1) / (∑ l, w l) := by
  let Z : ℝ := ∑ l, w l
  let Z' : ℝ := ∑ l, w' l
  let B : ℝ := (Fintype.card L : ℝ) * (E - 1)
  have hE0 : 0 ≤ E := by linarith
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hE)
  have hS : (∑ l, w l * h l) ≤ E * (∑ l, w' l * h l) + B := calc
    _ ≤ ∑ l, (E * (w' l * h l) + (E - 1)) := by
      apply Finset.sum_le_sum
      intro l _
      calc
        _ ≤ (E * w' l + (E - 1)) * h l :=
          mul_le_mul_of_nonneg_right (hcmp l) (hh l).1
        _ = E * (w' l * h l) + (E - 1) * h l := by ring
        _ ≤ _ := by
          exact add_le_add le_rfl (mul_le_of_le_one_right (sub_nonneg.mpr hE) (hh l).2)
    _ = _ := by simp [B, Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul]; ring
  have hZcmp : Z' ≤ E * Z + B := calc
    _ ≤ ∑ l, (E * w l + (E - 1)) := Finset.sum_le_sum fun l _ => hcmp' l
    _ = _ := by simp [Z, B, Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul]; ring
  let r := normalizedWeightedAverage w' h
  have hr0 : 0 ≤ r :=
    div_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (hw' l) (hh l).1) hZ'.le
  have hr1 : r ≤ 1 := (div_le_one hZ').mpr <|
    Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (hw' l) (hh l).2
  have hrZ : r * Z' = ∑ l, w' l * h l := div_mul_cancel₀ _ hZ'.ne'
  have hmain : (∑ l, w l * h l) ≤ (E ^ 2 * r) * Z + (Fintype.card L : ℝ) * (E ^ 2 - 1) :=
    calc
      _ ≤ E * (r * Z') + B := by rw [hrZ]; exact hS
      _ ≤ E * (r * (E * Z + B)) + B :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZcmp hr0) hE0) le_rfl
      _ ≤ E * (1 * B) + B + (E ^ 2 * r) * Z := by
        calc
          _ = E * (r * B) + B + (E ^ 2 * r) * Z := by ring
          _ ≤ _ := by
            gcongr
      _ = _ := by dsimp [B]; ring
  dsimp only [normalizedWeightedAverage] at ⊢
  change (∑ l, w l * h l) / Z ≤ E ^ 2 * r + (Fintype.card L : ℝ) * (E ^ 2 - 1) / Z
  apply (div_le_iff₀ hZ).2
  rw [add_mul, div_mul_cancel₀ _ hZ.ne']
  exact hmain

theorem exponentialAdditiveError_le {a γ x H u n : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hx : 0 ≤ x) (hH : 1 ≤ H) (hu : 0 ≤ u)
    (hn : 0 < n) (hnLarge : 8 * a / γ ≤ n) (hexpH : Real.exp H = 32 * a / γ) :
    let T := x + H + u
    let η := 8 * T / γ
    Real.exp x * (Real.exp (2 * a * η / n) - 1) / (Real.exp (η * γ / 2) - 1) ≤
      Real.exp (-u) / n := by
  dsimp only
  let T := x + H + u
  have hT : 1 ≤ T := by dsimp only [T]; linarith
  let η := 8 * T / γ
  let z := 2 * a * η / n
  have hη : 0 ≤ η := div_nonneg (by linarith) hγ.le
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hη) hn.le
  have hηeq : η * γ / 2 = 4 * T := by dsimp only [η]; field_simp; ring
  have hzle : z ≤ 2 * T := by
    apply (div_le_iff₀ hn).2
    have h := mul_le_mul_of_nonneg_right hnLarge (show 0 ≤ 2 * T by linarith)
    convert h using 1 <;> dsimp only [η] <;> ring
  have h1 : 1 ≤ Real.exp (4 * T) / 2 := by
    have := Real.add_one_le_exp (4 * T)
    linarith
  have hden : 0 < Real.exp (4 * T) - 1 := by
    have := Real.exp_pos (4 * T)
    linarith
  have hnum : 0 ≤ Real.exp x * (Real.exp z - 1) :=
    mul_nonneg (Real.exp_nonneg x) (sub_nonneg.mpr (Real.one_le_exp hz))
  have hzexp : Real.exp z - 1 ≤ z * Real.exp z := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_nonneg z)
    have he : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
    rw [he] at h
    linarith
  have hratio : Real.exp z / Real.exp (4 * T) ≤ Real.exp (-2 * T) := by
    rw [← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  have hfinal : T * Real.exp (-T) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp T) (Real.exp_nonneg (-T))
    have he : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
    rw [he] at h
    nlinarith [Real.exp_nonneg (-T)]
  change Real.exp x * (Real.exp z - 1) / (Real.exp (η * γ / 2) - 1) ≤ _
  rw [hηeq]
  calc
    _ ≤ Real.exp x * (Real.exp z - 1) / (Real.exp (4 * T) / 2) :=
      div_le_div_of_nonneg_left hnum (half_pos (Real.exp_pos _)) (by linarith)
    _ ≤ Real.exp x * (z * Real.exp z) / (Real.exp (4 * T) / 2) := by gcongr
    _ = (2 * Real.exp x * z) * (Real.exp z / Real.exp (4 * T)) := by ring
    _ ≤ (2 * Real.exp x * z) * Real.exp (-2 * T) := by gcongr
    _ = Real.exp (-u) / n * (T * Real.exp (-T)) := by
      have he : Real.exp x * Real.exp H * Real.exp (-2 * T) =
          Real.exp (-u) * Real.exp (-T) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [T]
        ring
      dsimp only [z, η]
      calc
        _ = (Real.exp x * (32 * a / γ) * Real.exp (-2 * T)) * (T / n) := by ring
        _ = _ := by rw [← hexpH, he]; ring
    _ ≤ _ := mul_le_of_le_one_right (div_nonneg (Real.exp_nonneg _) hn.le) hfinal

theorem sum_positiveMass_le_of_expectation_le (p q : Lottery L) {ε δ : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ f : L → ℝ, (∀ l, 0 ≤ f l ∧ f l ≤ 1) →
      Lottery.expectation p f ≤ Real.exp ε * Lottery.expectation q f + δ) :
    (∑ l : L, max (Lottery.realMass p l - Lottery.realMass q l) 0) ≤
      Real.exp ε - 1 + δ := by
  classical
  let S : Set L := {l | Lottery.realMass q l ≤ Lottery.realMass p l}
  let f : L → ℝ := S.indicator (fun _ => 1)
  have hf (l : L) : 0 ≤ f l ∧ f l ≤ 1 := by
    by_cases hl : l ∈ S <;> simp [f, Set.indicator_of_mem, Set.indicator_of_notMem, hl]
  have he (r : Lottery L) : Lottery.expectation r f = Lottery.eventProbability r S := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l ∈ S <;> simp [f, Set.indicator_of_mem, Set.indicator_of_notMem, hl]
  have hs : (∑ l : L, max (Lottery.realMass p l - Lottery.realMass q l) 0) =
      Lottery.eventProbability p S - Lottery.eventProbability q S := by
    unfold Lottery.eventProbability
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l ∈ S
    · have hl' : 0 ≤ Lottery.realMass p l - Lottery.realMass q l := sub_nonneg.mpr hl
      simp [max_eq_left hl', Set.indicator_of_mem hl]
    · have hl' : Lottery.realMass p l - Lottery.realMass q l ≤ 0 :=
        sub_nonpos.mpr (le_of_lt (lt_of_not_ge hl))
      simp [max_eq_right hl', Set.indicator_of_notMem hl]
  rw [hs]
  have hevent := h f hf
  rw [he, he] at hevent
  have hprod := mul_le_of_le_one_right (sub_nonneg.mpr (Real.one_le_exp hε))
    (Lottery.eventProbability_le_one q S)
  linarith

end

end MetricVoting.Proposed


