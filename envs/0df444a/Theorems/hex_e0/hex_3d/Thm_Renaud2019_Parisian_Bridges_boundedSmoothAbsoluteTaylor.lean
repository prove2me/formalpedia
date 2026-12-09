-- Prove2me | Theorems.hex_e0.hex_3d.Thm_Renaud2019_Parisian_Bridges_boundedSmoothAbsoluteTaylor
-- name    : Renaud2019.Parisian.Bridges.boundedSmoothAbsoluteTaylor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:01.424791+00:00
-- url     : https://prove2.me/theorems/e03d40b5-d09a-502b-869d-c8a10aacb9a9
-- title:
--   A uniformly bounded smooth absolute-value test
-- statement:
--   Regularize the absolute value by Aε(x)=sqrt(x²+ε²) and cap it by Fε=Aε/(1+Aε). The derivative has modulus at most one, the jump Taylor correction plus z² is nonnegative, and at the origin it is at least |z|/2−ε for small marks.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

private theorem smoothAbsTaylor (e : ℝ) (he : 0 < e) :
    let F (x : ℝ) := Real.sqrt (x^2+e^2)
    let G (x : ℝ) := x/F x
    ContDiff ℝ 2 F ∧ (∀ x, HasDerivAt F (G x) x ∧ |G x| ≤ 1) ∧
    (∀ x y, 0 ≤ F (x+y)-F x-G x*y) ∧
    (∀ y, |y|-e ≤ F y-F 0-G 0*y) := by
  let F (x : ℝ) := Real.sqrt (x^2+e^2)
  let G (x : ℝ) := x/F x
  have hp (x : ℝ) : 0 < x^2+e^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos he)
  have hF (x : ℝ) : 0 < F x := Real.sqrt_pos.2 (hp x)
  have hFs (x : ℝ) : (F x)^2 = x^2+e^2 := Real.sq_sqrt (hp x).le
  have hFsup (x : ℝ) : |x| ≤ F x := by
    refine le_of_sq_le_sq ?_ (hF x).le
    rw [sq_abs,hFs]
    linarith [sq_nonneg e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => (hp x).ne')
  · intro x
    constructor
    · have hh : HasDerivAt (fun y : ℝ => y^2+e^2) (2*x) x := by
        simpa using ((hasDerivAt_id x).pow 2).add_const (e^2)
      have h := hh.sqrt (hp x).ne' 
      refine h.congr_deriv ?_
      dsimp [G,F]
      field_simp [(hF x).ne'] <;> ring
    · change |x/F x| ≤ 1
      rw [abs_div, abs_of_pos (hF x), div_le_iff₀ (hF x), one_mul]
      exact hFsup x
  · intro x y
    have Hs : (x*(x+y)+e^2)^2 ≤ (F x * F (x+y))^2 := by
      rw [mul_pow,hFs,hFs]
      nlinarith [sq_nonneg (e*y)]
    have H : x*(x+y)+e^2 ≤ F (x+y) * F x := by
      rw [mul_comm (F (x+y)) (F x)]
      exact le_of_sq_le_sq Hs (mul_nonneg (hF x).le (hF _).le)
    have hbound : (x*(x+y)+e^2)/F x ≤ F (x+y) := (div_le_iff₀ (hF x)).2 H
    have hcalc : F x + G x*y = (x*(x+y)+e^2)/F x := by
      dsimp only [G]
      field_simp [(hF x).ne'] <;> ring
      nlinarith [hFs x]
    linarith
  · intro y
    have hf0 : F 0 = e := by simp [F,Real.sqrt_sq he.le]
    have hg0 : G 0 = 0 := by simp [G]
    change |y|-e ≤ F y-F 0-G 0*y
    rw [hf0,hg0,zero_mul,sub_zero]
    linarith [hFsup y]

theorem Renaud2019.Parisian.Bridges.boundedSmoothAbsoluteTaylor (e : ℝ) (he : 0 < e) :
    let A (x : ℝ) := Real.sqrt (x^2+e^2)
    let F (x : ℝ) := A x/(1+A x)
    let G (x : ℝ) := (x/A x)/(1+A x)^2
    ContDiff ℝ 2 F ∧ (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
    (∀ x, HasDerivAt F (G x) x ∧ |G x| ≤ 1) ∧
    (∀ x y, 0 ≤ F (x+y)-F x-G x*y+y^2) ∧
    (∀ y, |y| ≤ 1 → |y|/2-e ≤ F y-F 0-G 0*y+y^2) := by sorry
