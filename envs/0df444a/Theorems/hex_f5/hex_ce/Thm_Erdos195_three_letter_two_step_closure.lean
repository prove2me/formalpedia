-- Prove2me | Theorems.hex_f5.hex_ce.Thm_Erdos195_three_letter_two_step_closure
-- name    : Erdos195.three_letter_two_step_closure
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-12-15T05:12:19.0539+00:00
-- url     : https://prove2.me/theorems/f5ce1605-f75a-51f0-939e-41728a5e57ce
-- title:
--   Sharp length threshold: every $3$-letter tree-safe word admits a two-step backward closure
-- statement:
--   Every tree-safe three-letter word $T = [a, b, c]$ with distinct integers $a, b, c$ contains a fully open in-order pair $(x, y)$ ($2y - x \notin T$ and $3y - 2x \notin T$) whose two-step backward closure is tree-safe:
--
--   $$\exists \theta_1,\ \mathrm{Safe}(\prec_{\theta_1}, T \cdot (3y - 2x)) \quad\text{and}\quad \exists \theta_2,\ \mathrm{Safe}(\prec_{\theta_2}, T \cdot (3y - 2x) \cdot (2y - x)).$$
--
--   Together with `Erdos195.no_universal_two_step_closure` (which exhibits the $4$-letter counterexample $[0, -6, 14, -23]$), this establishes that $4$ is the exact minimal length at which universal two-step backward closure fails.
-- source:
--   Erdős Problem 195 (https://www.erdosproblems.com/195); tree-witness sink-step framework (sharp companion to milestone #163)

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Erdos195_tree

namespace Erdos195

theorem three_letter_two_step_closure (a b c : ℤ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hS : ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) [a, b, c]) :
    ∃ x y : ℤ, x ∈ ([a, b, c] : List ℤ) ∧ y ∈ ([a, b, c] : List ℤ) ∧
      ([a, b, c] : List ℤ).idxOf x < ([a, b, c] : List ℤ).idxOf y ∧
      2 * y - x ∉ ([a, b, c] : List ℤ) ∧ 3 * y - 2 * x ∉ ([a, b, c] : List ℤ) ∧
      (∃ θ₁ : ℕ → ℤ → Bool, Safe (treeLt θ₁) ([a, b, c] ++ [3 * y - 2 * x])) ∧
      (∃ θ₂ : ℕ → ℤ → Bool, Safe (treeLt θ₂) ([a, b, c] ++ [3 * y - 2 * x, 2 * y - x])) := by sorry

end Erdos195
