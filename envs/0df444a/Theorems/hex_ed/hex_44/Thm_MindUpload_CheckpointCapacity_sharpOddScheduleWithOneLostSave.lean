-- Prove2me | Theorems.hex_ed.hex_44.Thm_MindUpload_CheckpointCapacity_sharpOddScheduleWithOneLostSave
-- name    : MindUpload.CheckpointCapacity.sharpOddScheduleWithOneLostSave
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T12:38:18.18167+00:00
-- url     : https://prove2.me/theorems/ed44cfed-9fc0-5588-a860-ce52307ee7da
-- title:
--   Sharp workload capacity when a single simulation checkpoint is unavailable
-- statement:
--   Split a sequential simulation into $2n+1$ intervals between saves, with a reliable initial state and no need to restart after completion. An interruption can occur anywhere, and at most one intermediate save is unavailable. If the most recent save is unavailable, restart at the previous one. Model the worst re-execution work over an interval by its entire length. Each interval must contain at most $C$ units of work, and re-execution must not exceed $B$ units. Work amounts are nonnegative integers; the computation is assumed arbitrarily divisible at the unit scale, and saving, loading and communication times are excluded.
--
--   In order, the interval lengths are $a_0,b_0,a_1,b_1,\ldots,a_{n-1},b_{n-1},a_n$. Each length is at most both $C$ and $B$, and any consecutive pair must have sum at most $B$: for $0\le i<n$ both $a_i+b_i\le B$ and $b_i+a_{i+1}\le B$. Write $W$ for their sum. Prove that the largest possible $W$ under these constraints is
--   $$W_{\max}=n\min(B,2C)+\min(B,C).$$
--   The upper bound must apply to every schedule, and there must be a schedule attaining it. For instance, with $n=2$, $C=4$ and $B=5$, a schedule of lengths $(4,1,4,1,4)$ attains $14$, while a nearly even split $(3,3,3,3,2)$ violates the adjacent-pair cap. The result helps distinguish a nominal workload budget from a restart budget in a simplified simulation checkpoint audit. It does not assume every interval is nonempty or address loss of multiple saves, partial-state restoration or measured hardware performance.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic

open scoped BigOperators

namespace MindUpload.CheckpointCapacity

theorem sharpOddScheduleWithOneLostSave (n C B : ℕ) :
    let valid := fun (a : Fin (n+1) → ℕ) (b : Fin n → ℕ) =>
      (∀ j, a j ≤ C ∧ a j ≤ B) ∧ (∀ i, b i ≤ C ∧ b i ≤ B) ∧
      (∀ i, a i.castSucc + b i ≤ B ∧ b i + a i.succ ≤ B)
    let work := fun (a : Fin (n+1) → ℕ) (b : Fin n → ℕ) =>
      (∑ i : Fin n, (a i.castSucc + b i)) + a (Fin.last n)
    let cap := n * min B (2*C) + min B C
    (∀ a b, valid a b → work a b ≤ cap) ∧
    (∃ a b, valid a b ∧ work a b = cap) := by sorry

end MindUpload.CheckpointCapacity
