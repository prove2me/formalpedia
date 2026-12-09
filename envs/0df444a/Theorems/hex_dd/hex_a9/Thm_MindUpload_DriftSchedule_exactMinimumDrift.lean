-- Prove2me | Theorems.hex_dd.hex_a9.Thm_MindUpload_DriftSchedule_exactMinimumDrift
-- name    : MindUpload.DriftSchedule.exactMinimumDrift
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T14:36:16.092134+00:00
-- url     : https://prove2.me/theorems/dda93e30-619f-5faa-bd71-d0eb87bc3116
-- title:
--   Sharp minimax ordering of balanced benchmark trials under bounded baseline drift
-- statement:
--   A validation run compares two conditions using $2m$ sequential trials, equally split between the conditions. Index the slots by $i=0,\ldots,2m-1$ and encode the chosen order by $s_i\in\{-1,1\}$ with $\sum_i s_i=0$. The baseline offset $d_i$ at slot $i$ is unknown. The initial offset can be arbitrary, and the only restrictions are $|d_i-d_{i-1}|\le b_i$ for each $1\le i<2m$, with known nonnegative integer budgets $b_i$. All offsets are integers. The resulting baseline bias in the difference of condition totals is $\sum_i s_i d_i$.
--
--   Prove that there is a balanced ordering for which the absolute bias is at most a proposed tolerance $D$ for every compatible drift trace if and only if
--   $$
--   D\ge\sum_{1\le i<2m,\ i\text{ odd}} b_i.
--   $$
--   The order is chosen before the drift trace. For example, with four trials and gap budgets $1,5,1$, the minimum worst-case absolute bias is $2$. The block order AABB instead permits bias of magnitude $12$. The statement uses differences of totals; for equal nonempty groups, divide by $m$ to express the bound for means.
--
--   The public validation guide motivates fixing comparison protocols before evaluating simulated responses. This is a deterministic additive-drift model with no carryover, independent per-gap bounds, and no restriction on the ordering besides balance. It is not a claim about biological drift or randomization inference.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace MindUpload.DriftSchedule

def Balanced (n : ℕ) (p : ℕ → ℤ) : Prop :=
  p 0 = 0 ∧ p n = 0 ∧
    ∀ i, i < n → p (i+1) = p i+1 ∨ p (i+1) = p i-1

def Bias (n : ℕ) (p d : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, (p (i+1)-p i)*d i

def Allowed (n : ℕ) (b d : ℕ → ℤ) : Prop :=
  ∀ i, i < n → |d i-d (i-1)| ≤ b i

def Limit (n : ℕ) (b : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, if i%2=1 then b i else 0

end MindUpload.DriftSchedule

namespace MindUpload.DriftSchedule

theorem exactMinimumDrift (m : ℕ) (b : ℕ → ℤ) (hb : ∀ i, 0 ≤ b i) (D : ℤ) :
    (∃ p : ℕ → ℤ, Balanced (2*m) p ∧
      ∀ d, Allowed (2*m) b d → |Bias (2*m) p d| ≤ D) ↔
    Limit (2*m) b ≤ D := by sorry

end MindUpload.DriftSchedule
