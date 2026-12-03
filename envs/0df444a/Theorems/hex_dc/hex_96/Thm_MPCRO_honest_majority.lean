-- Prove2me | Theorems.hex_dc.hex_96.Thm_MPCRO_honest_majority
-- name    : MPCRO.honest_majority
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:54:36.801162+00:00
-- url     : https://prove2.me/theorems/dc9665d8-a5d8-5b12-81ed-7f4ddccc7079
-- title:
--   Honest-majority MPC needs $\Omega(t\ell\log q)$ communication
-- statement:
--   **Honest-majority MPC (Theorem 5.8).** There is a constant $C$ such that for all $1\le t$, $2t+2\le n$, $\ell$ and every finite field $K$ of size $q$, every $n$-party protocol for `hmSelect` relative to a random oracle with at most $Q$ queries, self-delimiting messages, error $\varepsilon$ and privacy $\delta$ against $t$ corruptions and $C(Q+1)^2$-query adversaries, where $2\varepsilon+6\delta\le 2/5$, has an input $x$ with
--   $$\mathbb E[\mathrm{cost}(x)] \;\ge\; \frac{t\,\ell\,\log_2 q}{100}.$$
-- source:
--   Hoover, Persiano, Yeo, "On the (Quantum) Communication Complexity of Secure MPC from a Random Oracle", arXiv:2611.04052, Theorem 5.8

import Definitions.hex_0e.hex_2b.Def_MPCRO

namespace MPCRO

theorem honest_majority : ∃ C : ℕ, ∀ (n t ℓ : ℕ) (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (X : Type) [Fintype X] [DecidableEq X] (ℓO : ℕ)
    (P : Protocol n X ℓO (fun _ => HMIn t ℓ K) (fun _ => K)) (Q : ℕ) (ε δ : ℝ),
    1 ≤ t → 2 * t + 2 ≤ n → P.QueryBound Q → P.SelfDelimiting → P.Correct (hmSelect n t ℓ K) ε →
    P.CutPrivate (hmSelect n t ℓ K) t δ (C * (Q + 1) ^ 2) → 2 * ε + 6 * δ ≤ 2 / 5 →
    ∃ x : Fin n → HMIn t ℓ K,
      (t * ℓ : ℝ) * Real.logb 2 (Fintype.card K) / 100 ≤ P.expCost x := by
  sorry

end MPCRO
