-- Prove2me | Theorems.hex_ec.hex_05.Thm_CapacitatedInventory_Discounted_theorem_2
-- name    : CapacitatedInventory.Discounted.theorem_2
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:36.785556+00:00
-- url     : https://prove2.me/theorems/ec059b23-3b20-48ef-a68f-b9eb7789afd3
-- title:
--   Theorem 2 — finite-horizon structure: convexity, base-stock optimality, monotone critical numbers
-- statement:
--   Throughout, $b>0$ is the production capacity, $c\ge 0$ the unit order cost, $0<\alpha<1$ the discount factor, $G$ the one-period expected cost of the post-order inventory level, and the demands $D_0, D_1, \dots$ are i.i.d. copies of a nonnegative demand $D$ with a density. The standing assumptions are Assumptions 1–3 of the paper: $G(y)\to\infty$ and $cy+G(y)\to\infty$ as $|y|\to\infty$; $G$ is $C^1$, nonnegative and convex; $G(y)=O(|y|^p)$ for a positive integer $p$; and $D$ has finite moments of all orders up to $p$.
--
--   Let $v_n, J_n, I_n$ be the finite-horizon functions ($v_0=J_0=I_0=0$, $J_n(y) = cy+G(y)+\alpha\mathbb E v_{n-1}(y-D)$, $I_n(x)=\min_{y\in[x,x+b]}J_n(y)$, $v_n(x) = -cx+I_n(x)$) and $y_n^*$ the smallest global minimizer of $J_n$. Then $\mathbb E\,v_n(y-D)$ exists and is finite for all $n\ge0$ and $y\in\mathbb R$ (so $J_n$ is well defined), and for all $n\ge 1$:
--
--   1. (a) $J_n$ is $C^1$ and convex, and it attains its global minimum; $y_n^*$, the smallest minimizer, exists.
--   2. (b) The optimal policy in period $n$ is $\delta[y_n^*]$: for every $x$, $\delta[y_n^*](x)\in Y(x)$ minimizes $J_n$ over $Y(x)$, so $J_n(\delta[y_n^*](x)) = I_n(x)$.
--   3. (c) $I_n$ and $v_n$ are $C^1$ and convex.
--   4. (d) $I_n'(x)\le I_{n-1}'(x)$ for $x\le y_n^*$.
--   5. (e) $J_{n+1}'(x)\le J_n'(x)$ for $x\le y_n^*$.
--   6. (f) $y_{n+1}^*\ge y_n^*$.
--   7. (g) $v_n(x)\ge 0$ and $v_n(x)\le v_{n+1}(x)$ for every $x$: the sequence $\{v_n(x)\}$ is nonnegative and nondecreasing in $n$.
--
--   These are the structural properties of the finite-horizon problem: a modified base-stock policy is optimal in each period, and the critical numbers increase with the horizon. Theorems 3 and 4 build on them.
--
--   **Formalization Note** Derivatives are Mathlib's `deriv`, which is the true derivative here because (a) and (c) assert continuous differentiability; $I_0 = 0$, so (d) at $n=1$ reads $I_1'(x)\le 0$.
--
--   Differences from the source:
--   - encoding: the remark before Theorem 2: 'each v_n(x) is O(|x|^p), so E v_{n-1}(y − D) exists and is finite, hence J_n is well defined' → a first conjunct: d ↦ v_n(y − d) is μ-integrable for every n ≥ 0 and y; reason: the expectation is a Bochner integral, which is 0 on non-integrable functions; the conjunct states the paper's own well-definedness claim so that J_n is the paper's function
--   - reading: (b) 'The optimal policy in period n is δ[y_n*]' → for every x, δ[y_n*](x) ∈ Y(x), it minimizes J_n over Y(x), and J_n(δ[y_n*](x)) = I_n(x); reason: this is the optimality of the action in the functional equation; the policy-level statement (the n-period cost of the base-stock sequence equals v_n and is minimal) is the separate milestone 'Section 3, remark after Theorem 2'
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), pp. 210-211 (PDF pp. 3-4), Theorem 2 (a)-(g); functional equations p. 210 (PDF p. 3)

import Mathlib
import Definitions.hex_a8.hex_2a.Def_CapacitatedInventory_Discounted_FiniteHorizon

open MeasureTheory

namespace CapacitatedInventory.Discounted

/-- **Theorem 2** (Federgruen–Zipkin 1986, pp. 210–211), together with the well-definedness of
`J_n` asserted just before it. Under the standing assumptions and capacity `b > 0`:
`E v_n(y - D)` is finite for all `n ≥ 0` and `y`; and for all `n ≥ 1`
(a) `J_n` is `C¹` and convex, and has a smallest global minimizer `y_n*`;
(b) the base-stock level `δ[y_n*](x)` is feasible and minimizes `J_n` over `Y(x)`, attaining `I_n(x)`;
(c) `I_n` and `v_n` are `C¹` and convex;
(d) `I_n'(x) ≤ I_{n-1}'(x)` for `x ≤ y_n*`;
(e) `J_{n+1}'(x) ≤ J_n'(x)` for `x ≤ y_n*`;
(f) `y_{n+1}* ≥ y_n*`;
(g) `v_n(x) ≥ 0` and `v_n(x) ≤ v_{n+1}(x)`. -/
theorem theorem_2 (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    (∀ n : ℕ, ∀ y : ℝ, Integrable (fun d => value M b n (y - d)) M.μ) ∧
    ∀ n : ℕ, 1 ≤ n →
      -- (a)
      (ContDiff ℝ 1 (J M b n) ∧ ConvexOn ℝ Set.univ (J M b n) ∧
        IsLeast (minimizers (J M b n)) (yStar M b n)) ∧
      -- (b)
      (∀ x : ℝ, baseStock b (yStar M b n) x ∈ feasibleSet b x ∧
        (∀ y ∈ feasibleSet b x, J M b n (baseStock b (yStar M b n) x) ≤ J M b n y) ∧
        J M b n (baseStock b (yStar M b n) x) = I M b n x) ∧
      -- (c)
      (ContDiff ℝ 1 (I M b n) ∧ ConvexOn ℝ Set.univ (I M b n) ∧
        ContDiff ℝ 1 (value M b n) ∧ ConvexOn ℝ Set.univ (value M b n)) ∧
      -- (d)
      (∀ x : ℝ, x ≤ yStar M b n → deriv (I M b n) x ≤ deriv (I M b (n - 1)) x) ∧
      -- (e)
      (∀ x : ℝ, x ≤ yStar M b n → deriv (J M b (n + 1)) x ≤ deriv (J M b n) x) ∧
      -- (f)
      yStar M b n ≤ yStar M b (n + 1) ∧
      -- (g)
      (∀ x : ℝ, 0 ≤ value M b n x ∧ value M b n x ≤ value M b (n + 1) x) := by sorry

end CapacitatedInventory.Discounted
