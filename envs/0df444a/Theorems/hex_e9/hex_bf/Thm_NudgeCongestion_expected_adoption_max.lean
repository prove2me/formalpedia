-- Prove2me | Theorems.hex_e9.hex_bf.Thm_NudgeCongestion_expected_adoption_max
-- name    : NudgeCongestion.expected_adoption_max
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:56.266067+00:00
-- url     : https://prove2.me/theorems/e9bf176f-3732-5e0a-b7cd-a56e9441f281
-- title:
--   Proof of Theorem 3.2 — summation by parts and maximization of expected adoption
-- statement:
--   Let $q(0) = 0$ with $q$ increasing and discretely concave, $K = \max_i \sum_j Z_{ij}$, $\Delta_r = q(r) - q(r-1)$ and $\Delta_{K+1} = 0$. For every allocation $X$ feasible for $Z, C$,
--   $$\sum_i q(k_i(X)) = \sum_{r=1}^K \Delta_r \mathrm{Cov}_r(X) = \sum_{t=1}^K (\Delta_t - \Delta_{t+1}) \sum_{r=1}^t \mathrm{Cov}_r(X).$$
--   If $X^*$ is an optimum of $\mathrm{CNA}(C, u)$ for an increasing, strictly discretely concave $u \ge 0$, then $\sum_i q(k_i(X^*)) \ge \sum_i q(k_i(X))$ for every $X$ feasible for $Z, C$.
--
--   Differences from the source:
--   - encoding: capacity vectors C ∈ ℕ^P and binary matrices Z, X → C : J → ℕ read only at programs of P; Z, X as finite sets of their 1-entries (pairs (i, j)); reason: every definition ignores coordinates outside P and X ⊆ Z forces zero load there, so the instances coincide
-- source:
--   arXiv:2610.08275v1, proof of Theorem 3.2, Appendix B.1.2, p. 38 (PDF 39)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_be.hex_c3.Def_NudgeCongestion_Cov

namespace NudgeCongestion

open Finset

/-- Proof of Theorem 3.2 (arXiv:2610.08275v1, p. 38): expected adoption maximization.  Let
`q(0) = 0`, `q` increasing and discretely concave, `K = max_i K_i`, `Δ_r = q(r) - q(r-1)` and
`Δ_{K+1} = 0`.  For every feasible `X`,
`∑_i q(k_i(X)) = ∑_{r=1}^K Δ_r Cov_r(X) = ∑_{t=1}^K (Δ_t - Δ_{t+1}) ∑_{r=1}^t Cov_r(X)`;
and an optimum `X*` of `CNA(C, u)` (u increasing, strictly discretely concave) maximizes
`∑_i q(k_i(X))` among the allocations feasible for `Z, C`. -/
theorem expected_adoption_max {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S]
    [DecidableEq J] (Z : Finset (S × J)) (C : J → ℕ) (u q : ℕ → ℝ) (Xs : Finset (S × J))
    (hq0 : q 0 = 0) (hqm : Monotone q) (hqc : DiscConcave q)
    (hu : IsCNAUtility u) (hopt : IsCNAOpt Z C u Xs) :
    (∀ X : Finset (S × J), IsFeasible Z C X →
      ∑ i : S, q (numNudges X i) =
          ∑ r ∈ Icc 1 (maxEligible Z), (q r - q (r - 1)) * (Cov r X : ℝ) ∧
      ∑ i : S, q (numNudges X i) =
          ∑ t ∈ Icc 1 (maxEligible Z),
            ((q t - q (t - 1)) -
              (if t + 1 ≤ maxEligible Z then q (t + 1) - q t else 0)) *
            ∑ r ∈ Icc 1 t, (Cov r X : ℝ)) ∧
    ∀ X : Finset (S × J), IsFeasible Z C X →
      ∑ i : S, q (numNudges X i) ≤ ∑ i : S, q (numNudges Xs i) := by sorry

end NudgeCongestion
