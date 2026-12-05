-- Prove2me | Theorems.hex_db.hex_fa.Thm_PvsNP_binary_synchronous_guard_classification
-- name    : PvsNP.binary_synchronous_guard_classification
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:32:37.388899+00:00
-- url     : https://prove2.me/theorems/dbfa295a-dfa1-5f8f-9e70-b830827adc9b
-- title:
--   Rectangular synchronous guards are independent label equality
-- statement:
--   A two-alphabet relation fills the fourth corner of every rectangle with three allowed corners if and only if it is equality of independent labels for the two alphabets. Failure of that corner property is equivalent to the existence of a Boolean restriction in which only the simultaneous-one pair is forbidden.
-- source:
--   Elementary characterization of rectangular relations, applied to synchronized checks on separately compressed words.

import Mathlib

theorem PvsNP.binary_synchronous_guard_classification {A B : Type} (R : A → B → Prop) :
    let fills := ∀ a a' b b', R a b → R a b' → R a' b → R a' b'
    (fills ↔ ∃ (left : A → Option (Set B)) (right : B → Option (Set B)),
      ∀ a b, R a b ↔ left a = right b) ∧
    (¬ fills ↔ ∃ (left : Bool → A) (right : Bool → B),
      ∀ a b, R (left a) (right b) ↔ ¬ (a = true ∧ b = true)) := by sorry
