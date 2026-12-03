-- Prove2me | Theorems.hex_f6.hex_c9.Thm_MPCRO_preprocessing
-- name    : MPCRO.preprocessing
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:54:39.431818+00:00
-- url     : https://prove2.me/theorems/f6c9041e-1ff1-5da4-bb0c-7d7d4778603a
-- title:
--   MPC with preprocessing needs $\Omega(n\ell\log q\cdot t/(n-t))$ communication
-- statement:
--   **MPC with preprocessing (Theorem 5.7).** There is a constant $C$ such that for all $1\le t<n$, $\ell$ and every finite field $K$ of size $q$, every $n$-party protocol for `select` relative to a random oracle with at most $Q$ queries, self-delimiting messages, error $\varepsilon$ and privacy $\delta$ against $t$ corruptions and $C(Q+1)^2$-query adversaries, where $2\varepsilon+6\delta\le 2/5$, has an input $x$ with
--   $$\mathbb E[\mathrm{cost}(x)] \;\ge\; \frac{n\,\ell\, t\,\log_2 q}{400\,(n-t)}.$$
-- source:
--   Hoover, Persiano, Yeo, "On the (Quantum) Communication Complexity of Secure MPC from a Random Oracle", arXiv:2611.04052, Theorem 5.7

import Definitions.hex_0e.hex_2b.Def_MPCRO

namespace MPCRO

theorem preprocessing : ∃ C : ℕ, ∀ (n t ℓ : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (X : Type) [Fintype X] [DecidableEq X] (ℓO : ℕ)
    (P : Protocol n X ℓO (fun _ => SelIn n ℓ K) (fun _ => K)) (Q : ℕ) (ε δ : ℝ),
    1 ≤ t → t + 1 ≤ n → P.QueryBound Q → P.SelfDelimiting → P.Correct (select n ℓ K) ε →
    P.CutPrivate (select n ℓ K) t δ (C * (Q + 1) ^ 2) → 2 * ε + 6 * δ ≤ 2 / 5 →
    ∃ x : Fin n → SelIn n ℓ K,
      (n * ℓ * t : ℝ) * Real.logb 2 (Fintype.card K) / (400 * ((n : ℝ) - t)) ≤ P.expCost x := by
  sorry

end MPCRO
