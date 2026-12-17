-- Prove2me | Theorems.hex_f6.hex_91.Thm_StableFairRandom_theorem_3_13
-- name    : StableFairRandom.theorem_3_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:39.856772+00:00
-- url     : https://prove2.me/theorems/f6917ce3-5d5d-531c-b0d0-3586e2efcbda
-- title:
--   Theorem 3.13 — ex ante stable allocations have utility-preserving lotteries, and every such lottery is ex post stable
-- statement:
--   Let $(I,J,(v_k))$ be a market satisfying the standing assumptions, and let $\pi\in\mathbb R^A_+$ be an ex ante stable fractional allocation. Then there exists a lottery allocation $\lambda\in\Delta(M)$ that induces $\pi$ and simultaneously attains every agent's concave-closure utility. Moreover, every lottery $\lambda\in\Delta(M)$ that induces $\pi$ and attains every agent's concave-closure utility is ex post stable: every allocation in its support is stable (Definition 2.2).
--
--   Differences from the source:
--   - encoding: lottery $\lambda\in\Delta(M)$ and $\sum_x\lambda_x v_k(x_k)$ → finitely supported `lam : (I → J → ℤ) →₀ ℝ`, nonnegative with total weight 1 and support in the feasible allocations; expected utility in `EReal`; reason: Lean convention; every distribution on the finite set $M$ is such a function and conversely
--   - encoding: bundle $x_k = x|_{A_k}$ with $A_i=\{i\}\times J$, $A_j=I\times\{j\}$ → worker bundle = row `x i : J → ℤ`, firm bundle = column `col x j : I → ℤ`; reason: the paper identifies $A_k$ with $k$'s potential partners (p. 5); same instances
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Theorem 3.13, p. 14

import Mathlib
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market

namespace StableFairRandom

/-- **Theorem 3.13** (Imamura and Kawase, arXiv:2606.18574v2, Theorem 3.13, p. 14). In a
market satisfying the standing assumptions, let `π ∈ ℝ^A_+` be an ex ante stable fractional
allocation. Then there is a lottery allocation `λ ∈ Δ(M)` that induces `π` and simultaneously
attains every agent's concave-closure utility. Moreover, every such lottery is ex post stable.

**Formalization Note.** "Every such lottery" is every `λ ∈ Δ(M)` that induces `π` and
satisfies `Σ_x λ_x v_k(x_k) = v̄_k(π_k)` for all `k`; ex post stability is Definition 2.2 for
every allocation in its support. Only ex ante stability (Definition 2.3, which includes
feasibility) is assumed, not the fairness conditions. -/
theorem theorem_3_13 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Market I J) (hM : M.IsValid) (hMN : M.IsMNat) (π : I → J → ℝ)
    (hπ : M.ExAnteStable π) :
    (∃ lam, M.IsLottery lam ∧ Induces lam π ∧ M.UtilityPreserving lam π) ∧
    ∀ lam, M.IsLottery lam → Induces lam π → M.UtilityPreserving lam π →
      M.IsExPostStable lam := by sorry

end StableFairRandom
