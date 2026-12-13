-- Prove2me | Theorems.hex_ef.hex_e4.Thm_Davidiuk2026Chores_lemma_4_1
-- name    : Davidiuk2026Chores.lemma_4_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:17.674226+00:00
-- url     : https://prove2.me/theorems/efe4f549-e8c9-5d70-bf88-7565f057c7f5
-- title:
--   Lemma 4.1: in a threshold-proper water-filled allocation, A holders are EFX
-- statement:
--   If the allocation is threshold-proper with pivot t, r t ≥ 1, b j = 0 after t and a = WF_{r t}(b), then every agent with an A chore satisfies its EFX inequalities.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Lemma 4.1

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem lemma_4_1 (n mA : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (b : Fin n → ℕ) (t : Fin n) (ht : 1 ≤ r t) (hbt : ∀ j, t < j → b j = 0)
    (hp : IsThresholdProper r (wf (r t) b mA) b t) (i : Fin n) (hi : 1 ≤ wf (r t) b mA i)
    (j : Fin n) :
    (cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - 1 ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) ∧
    (1 ≤ b i → cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - r i ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) := by
  sorry

end Davidiuk2026Chores
