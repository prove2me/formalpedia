-- Prove2me | Theorems.hex_df.hex_c3.Thm_OnlineListLabeling_theorem18_historyIndependentLower
-- name    : OnlineListLabeling.theorem18_historyIndependentLower
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:40:24.211088+00:00
-- url     : https://prove2.me/theorems/dfc3adb0-20bd-511c-ab01-0a9f2e671bf8
-- title:
--   Theorem 18 — history-independent lower bound
-- statement:
--   Let $n=(1-\varepsilon)m$, where $m^{-1/3}\le\varepsilon$ and $\varepsilon$ is at most a small positive constant. In any history-independent scheme, insert at a uniformly random rank from $\{1,\ldots,n+1\}$ and then delete the largest element. The expected sum of the two relabeling costs is $\Omega(\varepsilon^{-1}\log^{3/2}n)$. The expectation includes the random rank and the randomness of the scheme.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 15, Theorem 18. https://arxiv.org/pdf/2203.02763v3#page=16

import Definitions.hex_92.hex_e8.Def_OnlineListLabeling_BlockImbalance

namespace OnlineListLabeling

theorem theorem18_historyIndependentLower :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < C ∧ ∃ m₀ : ℕ, 2 ≤ m₀ ∧
      ∀ (m n ceiling : ℕ) (ε : ℝ), m₀ ≤ m → lowerDensity m n ε →
        reciprocalCubeRoot m ≤ ε → ε ≤ ε₀ → ∀ h : n + 1 ≤ ceiling,
          ∀ A : HistoryIndependent m ceiling, C / ε * logThreeHalves n ≤ randomPairCost A h := by sorry

end OnlineListLabeling
