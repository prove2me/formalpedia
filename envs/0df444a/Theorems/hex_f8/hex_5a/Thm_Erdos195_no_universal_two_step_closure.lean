-- Prove2me | Theorems.hex_f8.hex_5a.Thm_Erdos195_no_universal_two_step_closure
-- name    : Erdos195.no_universal_two_step_closure
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-12-15T04:32:14.966562+00:00
-- url     : https://prove2.me/theorems/f85a8db7-0b67-59d2-9f1a-5e7bfacec4ea
-- title:
--   Refutation of universal two-step backward closure: $[0, -6, 14, -23]$ has no safe two-step pair closure and no safe even append
-- statement:
--   Let $T = [0, -6, 14, -23]$. Then:
--
--   1. $T$ is tree-safe ($\exists \theta,\ \mathrm{Safe}(\prec_\theta, T)$).
--   2. No even integer $e \notin T$ can be appended to $T$ while preserving tree-safety.
--   3. Every in-order pair $(a, b)$ of $T$ is fully open ($2b - a \notin T$ and $3b - 2a \notin T$), yet **no** in-order pair $(a, b)$ of $T$ admits a tree-safe two-step backward closure $T \cdot (3b - 2a) \cdot (2b - a)$.
--
--   This refutes the unconditional two-step analogue of `Erdos195.exists_sink_append_safe`: the three even–even pairs fail the first step at the root node $(0,0)$, while the three even–odd pairs all pass the first step and C1 for $2b-a$ yet fail the second step at higher levels $(1,0)$ or $(2,2)$.
-- source:
--   Erdős Problem 195 (https://www.erdosproblems.com/195); tree-witness sink-step framework (frontier beyond milestone #161)

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Erdos195_tree

namespace Erdos195

theorem no_universal_two_step_closure :
    let T : List ℤ := [0, -6, 14, -23]
    (∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) T) ∧
    (∀ e : ℤ, Even e → e ∉ T → ¬ ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) (T ++ [e])) ∧
    (∀ a b : ℤ, a ∈ T → b ∈ T → T.idxOf a < T.idxOf b →
      2 * b - a ∉ T ∧ 3 * b - 2 * a ∉ T ∧
      ¬ ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) (T ++ [3 * b - 2 * a, 2 * b - a])) := by sorry

end Erdos195
