-- Prove2me | Definitions.hex_b7.hex_34.Def_MetricVoting_CameraReady_Lower_Common
-- name    : MetricVoting_CameraReady_Lower_Common
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:02:45.394413+00:00
-- url     : https://prove2.me/theorems/b734c9fb-52d9-5a94-8366-e1ac1fbfaca8
-- title:
--   Group bounds for low-distortion voting rules
-- statement:
--   A uniform bound on changes in winner-event probabilities under group replacements imposes a lower bound on its coefficients whenever the voting rule has distortion below three.

import Definitions.hex_a6.hex_e4.Def_MetricVoting_CameraReady_Lower_Construction_Metric
import Definitions.hex_f4.hex_52.Def_MetricVoting_CameraReady_Lower_Construction_Groups

set_option autoImplicit false

namespace MetricVoting.CameraReady.Lower

open scoped BigOperators Classical ENNReal
noncomputable section
universe v

private theorem coordinate_bound {I S C : Type*} [Fintype I] [Fintype S] [Nonempty S]
    [DecidableEq I] [Fintype C] (p : (I → S) → Lottery C) (f : C → S)
    (i : I) {A B : ℝ}
    (h : ∀ (x : I → S) (t : S),
      releasedWinnerProbability (p (Function.update x i t)) {c | f c = t} ≤
        A * releasedWinnerProbability (p x) {c | f c = t} + B) :
    ∑ x : I → S, releasedWinnerProbability (p x) {c | f c = x i} ≤
      (Fintype.card (I → S) : ℝ) * (A / (Fintype.card S : ℝ) + B) := by
  let hit (x : I → S) := releasedWinnerProbability (p x) {c | f c = x i}
  have hsum (x : I → S) :
      ∑ t : S, hit (Function.update x i t) ≤ A + (Fintype.card S : ℝ) * B := by
    calc
      _ ≤ ∑ t : S, (A * releasedWinnerProbability (p x) {c | f c = t} + B) := by
        apply Finset.sum_le_sum
        intro t _
        simpa [hit] using h x t
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_event_fibers]
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ hsum x)
  rw [sum_update] at htotal
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  have hS : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  change ∑ x, hit x ≤ _
  apply le_of_mul_le_mul_left ?_ hS
  calc
    _ ≤ _ := htotal
    _ = _ := by field_simp

theorem group_bound {C : Type v} [Fintype C] [Nonempty C]
    {n q a b : ℕ} [NeZero n] (G : RuleFamily.{0, v} C) {α A B : ℝ}
    (hα : α ≤ 2) (hG : ruleDistortion (RuleFamily.fixed (V := Fin n) G) ≤ ENNReal.ofReal (3 - α))
    (hq : 0 < q) (_hqn : q ≤ n) (ha : 0 < a) (hm : a ^ q ≤ Fintype.card C)
    (hb : (n + q - 1) / q ≤ b) (_hA : 0 ≤ A)
    (hchange : ∀ (σ τ : Profile (Fin n) C) (D : Finset (Fin n)), D.card ≤ b →
      (∀ v, v ∉ D → σ v = τ v) → ∀ E : Set C, releasedWinnerProbability (G.outcome σ) E ≤
        A * releasedWinnerProbability (G.outcome τ) E + B) :
    α / 2 ≤ A / (a : ℝ) + B := by
  classical
  letI : NeZero a := ⟨ha.ne'⟩
  let X := Fin q → Fin a
  have hcard : Fintype.card X ≤ Fintype.card C := by simpa [X] using hm
  obtain ⟨e : X ↪ C⟩ := Function.Embedding.nonempty_of_card_le hcard
  let T : C → X := Function.invFun e
  have hrep (x : X) : T (e x) = x := Function.leftInverse_invFun e.injective x
  let g : Fin n → Fin q := voterGroup hq
  let E (i : Fin q) (t : Fin a) : Set C := {c | T c i = t}
  let σ (x : X) : Profile (Fin n) C := fun w ↦ tierOrder (E (g w) (x (g w)))
  let p (x : X) := G.outcome (σ x)
  have hlower (x : X) : (n : ℝ) * (α / 2) ≤
      ∑ w : Fin n, releasedWinnerProbability (p x) (E (g w) (x (g w))) := by
    have hr : ∃ c : C, ∀ w : Fin n, c ∈ E (g w) (x (g w)) := by
      exact ⟨e x, fun w ↦ congrFun (hrep x) (g w)⟩
    simpa [p, σ] using tier_hit_sum (RuleFamily.fixed G) hα hG
      (fun w ↦ E (g w) (x (g w))) hr
  have hupper (w : Fin n) :
      ∑ x : X, releasedWinnerProbability (p x) (E (g w) (x (g w))) ≤
        (Fintype.card X : ℝ) * (A / (a : ℝ) + B) := by
    have hlocal (x : X) (t : Fin a) :
        releasedWinnerProbability (p (Function.update x (g w) t)) (E (g w) t) ≤
          A * releasedWinnerProbability (p x) (E (g w) t) + B := by
      apply hchange _ _ (votersInGroup hq (g w)) (votersInGroup_card hq hb _)
      intro u hu
      have hne : g u ≠ g w := by simpa [votersInGroup, g] using hu
      simp [σ, Function.update_of_ne hne]
    simpa [X, E] using coordinate_bound p (fun c ↦ T c (g w)) (g w) hlocal
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ hlower x)
  have hup := Finset.sum_le_sum (s := Finset.univ) (fun w _ ↦ hupper w)
  rw [Finset.sum_comm] at hlo
  have h := hlo.trans hup
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hX : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left (a := (Fintype.card X : ℝ) * n) _ (mul_pos hX hn)
  linarith only [h]

end
end MetricVoting.CameraReady.Lower


