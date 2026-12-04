-- Prove2me | Theorems.hex_1a.hex_4c.Thm_MetricVoting_Proposed_optimalBoundsBelowThree
-- name    : MetricVoting.Proposed.optimalBoundsBelowThree
-- status  : Proved
-- author  : @ssakaue
-- created : 2026-12-04T07:37:47.397145+00:00
-- url     : https://prove2.me/theorems/1a4ca92f-5c5f-5869-aa42-77f14a43dd85
-- title:
--   Optimal rates for deletion sensitivity and differential privacy of the released winner under a fixed metric distortion bound below three
-- statement:
--   An ordinal voting rule assigns a distribution over candidates to each profile of strict rankings. For a ranking profile $\sigma$ and a consistent pseudometric $d$, a candidate's social cost is its mean distance to the voters. Write $\mathrm{OPT}_{d,\sigma}$ for the minimum social cost among the candidates.
--
--   Let $\varepsilon_{\mathsf{dist}}\coloneqq7\gamma/4$, where $\gamma$ is the absolute energy gap from the bounded-randomness list construction. The modified Gibbs rule $Q$ satisfies the following bounds for absolute constants $C,B>0$. For each fixed $0<\alpha\le\varepsilon_{\mathsf{dist}}$, there are positive constants $c,b$ and integer thresholds $M,N$ with $N\ge2$. Fix any set of $m\ge M$ candidates. The rule $Q$ has distortion at most $3-\alpha$ on this set. For every finite nonempty voter set, every ranking profile $\sigma$, and every consistent pseudometric $d$, the winner's expected social cost is at most $(3-\alpha)\,\mathrm{OPT}_{d,\sigma}$, including when the optimum is zero. Consider any rule $G$ on the same candidate set satisfying this distortion bound, and let $n$ be the number of voters.
--
--   * For every $n\ge2$, the worst-case deletion sensitivity of $Q$ on any $n$-voter set is at most $C\min\{1,(\log m)/n\}$. The worst-case deletion sensitivity of $G$ on voters labeled $1,\ldots,n$ is at least $c\min\{1,(\log m)/n\}$.
--   * For every $n\ge N$, releasing a single winner from $Q$ on any $n$-voter set is $(B(\log m)/n,1/n)$-differentially private under replacement of one ranking. If releasing a winner from $G$ on voters labeled $1,\ldots,n$ is $(\varepsilon_{\mathsf{DP}},1/n)$-differentially private, then $\varepsilon_{\mathsf{DP}}\ge b(\log m)/n$.
--
--   Deletion sensitivity takes the supremum over ranking profiles, consistent pseudometrics with positive optimum, and voters to delete. It measures the Earth Mover's Distance between the two winner distributions using the original candidate distances, divided by the pre-deletion optimum.
-- source:
--   S. Sakaue, K. Fujii, S. Kumabe, and Y. Yoshida, “Sensitivity and Differential Privacy in Metric Voting with Distortion below Three.” Combines Theorems 6.2 and 7.1 with the fixed-distortion lower bounds in Theorems E.7 and E.8. https://arxiv.org/abs/2607.26388

import Definitions.hex_71.hex_af.Def_MetricVoting_CameraReady_Statements

open MetricVoting MetricVoting.Proposed
open scoped BigOperators Classical ENNReal
set_option autoImplicit false
universe v

theorem MetricVoting.Proposed.optimalBoundsBelowThree :
    ∃ (F : OrdinalRule.{v}) (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ α : ℝ, 0 < α → α ≤ paperGap →
        ∃ (a b : ℝ) (M N : ℕ), 0 < a ∧ 0 < b ∧ 2 ≤ N ∧
          ∀ (C : Type v) [Fintype C] [Nonempty C], M ≤ Fintype.card C →
            HasDistortionAtMost (F C) (3 - α) ∧
            ∀ (V : Type) [Fintype V] [Nonempty V],
              let n := Fintype.card V
              let r := logRate (Fintype.card C) n
              (∀ hn : 2 ≤ n,
                DeletionSensitivityAtMost (F C) V hn (A * min 1 r) ∧
                ∀ G : RuleFamily.{0, v} C, HasDistortionAtMost G (3 - α) →
                  ENNReal.ofReal (a * min 1 r) ≤ Sensitivity.worstCaseSensitivity G n hn) ∧
              (N ≤ n →
                ApproxDifferentiallyPrivate (RuleFamily.fixed (V := V) (F C))
                  (B * r) (1 / (n : ℝ)) ∧
                ∀ G : RuleFamily.{0, v} C, HasDistortionAtMost G (3 - α) →
                  ∀ ε : ℝ, WinnerDP G n Fintype.card_pos ε (1 / (n : ℝ)) → b * r ≤ ε) := by sorry
