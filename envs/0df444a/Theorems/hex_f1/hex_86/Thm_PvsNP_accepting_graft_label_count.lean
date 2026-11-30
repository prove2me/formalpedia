-- Prove2me | Theorems.hex_f1.hex_86.Thm_PvsNP_accepting_graft_label_count
-- name    : PvsNP.accepting_graft_label_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T10:52:17.82161+00:00
-- url     : https://prove2.me/theorems/f186a816-8b4f-5518-b4dd-2eccd5b331d5
-- title:
--   Number of labels for accepting two-run grafts
-- statement:
--   A fixed target test accepts when the sum of a local syndrome and an exterior syndrome equals the target in a right-cancellative additive semigroup. Every local pattern has an accepting exterior completion. Labels range over a finite type and may depend on the entire completion. If two accepting completions share a label, the local part of the second can replace that of the first while preserving acceptance. The labels used by accepting completions are at least as numerous as the local syndromes.
-- source:
--   Exterior completions for two-pass moment and fingerprint predicates.

import Mathlib

set_option autoImplicit false

theorem PvsNP.accepting_graft_label_count {Local Exterior Label Syndrome : Type} [AddRightCancelSemigroup Syndrome] [Finite Label]
    (encode : Local → Exterior → Label) (inside : Local → Syndrome)
    (outside : Exterior → Syndrome) (target : Syndrome)
    (completes : ∀ x, ∃ e, inside x + outside e = target)
    (safe : ∀ x y e f, inside x + outside e = target → inside y + outside f = target →
      encode x e = encode y f → inside y + outside e = target) :
    Nat.card (Set.range inside) ≤
      Nat.card {label : Label // ∃ x e, inside x + outside e = target ∧ encode x e = label} := by sorry
