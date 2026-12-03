-- Prove2me | Theorems.hex_f1.hex_b7.Thm_MindUploadCheckpoint_exact_resume_and_binary_checkpoint_injective
-- name    : MindUploadCheckpoint.exact_resume_and_binary_checkpoint_injective
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:30:13.266602+00:00
-- url     : https://prove2.me/theorems/f1b7bab6-b637-5f74-a015-b0ca32835993
-- title:
--   Exact save and resume for fixed-delay feedback: a sharp checkpoint requirement
-- statement:
--   Fix a known delay d. Two deterministic runs governed by x(t+d+1) = F(x(t+d), x(t), u(t)) with the same future inputs agree forever if their saved d+1 consecutive states agree. Conversely, for the binary delay-copy recurrence x(t+d+1) = x(t), any checkpoint from which the first d+1 resumed bits can be recovered exactly must encode the d+1 saved bits injectively: the first resumed cycle reproduces those bits. Thus a checkpoint storing only selected raw slots cannot omit one in this model. This is a mathematical test of the R10 save/resume requirement, not a general physiological or closed-loop stability claim.
-- source:
--   Formalization inspired by mind-upload.com research plan R10 / MAM-BODY, https://github.com/yasufumi-nakata/mind-upload/blob/dda96aa4a9c0dd23a20d178ab84ca298f0020b9d/content/research_plan.py#L93-L94 ; the fixed-delay recurrence and binary witness are explicit idealizations, not quoted results.

import Lean

namespace MindUploadCheckpoint
theorem exact_resume_and_binary_checkpoint_injective
    (d : Nat) :
    (∀ (S U : Type) (step : S → S → U → S)
      (x y : Nat → S) (u : Nat → U),
      (∀ t, x (t + d + 1) = step (x (t + d)) (x t) (u t)) →
      (∀ t, y (t + d + 1) = step (y (t + d)) (y t) (u t)) →
      (∀ i, i ≤ d → x i = y i) →
      ∀ i, x i = y i) ∧
    (∀ (C : Type) (encode : (Fin (d + 1) → Bool) → C)
      (future : C → Fin (d + 1) → Bool),
      (∀ (h : Fin (d + 1) → Bool) (x : Nat → Bool),
        (∀ i : Fin (d + 1), x i.val = h i) →
        (∀ t, x (t + d + 1) = x t) →
        ∀ i : Fin (d + 1), future (encode h) i = x (i.val + d + 1)) →
      ∀ h₁ h₂, encode h₁ = encode h₂ → h₁ = h₂) := by sorry
end MindUploadCheckpoint
