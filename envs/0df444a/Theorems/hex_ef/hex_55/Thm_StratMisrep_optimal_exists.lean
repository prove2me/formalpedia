-- Prove2me | Theorems.hex_ef.hex_55.Thm_StratMisrep_optimal_exists
-- name    : StratMisrep.optimal_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:02:59.912398+00:00
-- url     : https://prove2.me/theorems/ef559ba6-425c-5766-af50-31b083f448e7
-- title:
--   Existence of an optimal contest for $(\hat P_\alpha)$
-- statement:
--   **Existence of an optimal contest** (arXiv:2603.04173v1, Section A.3, p. 26; first assertion of Theorem 1, p. 11).
--
--   Let $F$ be a type distribution on $\Theta=[\underline\theta,\bar\theta]$ with a positive density, let $n>k\ge1$ be integers, $\eta>0$ and $\alpha\in(0,1)$. Then the symmetric program $(\hat P_\alpha)$
--
--   $$\sup_{Q,U}\ \mathbb E_\theta\big[\alpha\,\theta\,Q(\theta)+(1-\alpha)\,U(\theta)\big]$$
--
--   over interim allocations $Q:\Theta\to[0,1]$ that are monotone and satisfy the cumulative feasibility constraint $\int_\theta^{\bar\theta}Q\,dF\le\int_\theta^{\bar\theta}Q_E\,dF$ for all $\theta$, and utilities $U$ satisfying the incentive constraints (IC) of Lemma 2, has an optimal solution $(Q_\alpha,U_\alpha)$.
--
--   This is the existence half of Theorem 1. The structural half (the partition into no-tension, no-effort and efficient regions) is stated separately.
-- source:
--   Li--Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Section A.3 (p. 26), Theorem 1 (p. 11)

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program

namespace StratMisrep
theorem optimal_exists (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : ∃ Q U : ℝ → ℝ, IsOptimal D η α n k Q U := by sorry
end StratMisrep
