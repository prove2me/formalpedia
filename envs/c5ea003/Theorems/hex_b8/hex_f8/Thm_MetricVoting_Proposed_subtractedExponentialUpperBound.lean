-- Prove2me | Theorems.hex_b8.hex_f8.Thm_MetricVoting_Proposed_subtractedExponentialUpperBound
-- name    : MetricVoting.Proposed.subtractedExponentialUpperBound
-- status  : Proved
-- author  : @ssakaue
-- created : 2026-12-04T07:35:15.895876+00:00
-- url     : https://prove2.me/theorems/b8f8b20a-afc4-504b-a0ac-ac4a9f36a3fb
-- title:
--   A voting rule with simultaneous guarantees for distortion, deletion sensitivity, and differential privacy of the released winner
-- statement:
--   Consider a finite election with $m$ candidates and $n$ voters, both positive. Each voter gives a strict ranking. The social cost of a candidate is its mean distance to the voters in a pseudometric consistent with the rankings. For a ranking profile $\sigma$ and a consistent pseudometric $d$, write $\mathrm{OPT}_{d,\sigma}$ for the minimum social cost among the candidates.
--
--   Fix the list length $K$ and energy gap $\gamma$ from the bounded-randomness construction. For a ranking profile $\sigma$ and an ordered list $L$ of $K$ candidates, let $\lambda_\sigma(L)$ be its biased-metric energy. The lottery that draws a uniform position of $L$ has worst-case distortion $1+2\lambda_\sigma(L)$ on $\sigma$. Set $D\coloneqq 1-\gamma/2$, $a\coloneqq 4(D+1)(KD+1)$, and
--   $$
--   \eta\coloneqq \frac{8}{\gamma}\left(K\log m+\log\frac{32a}{\gamma}\right).
--   $$
--   For $m\ge 2$, sample an ordered list, allowing repetitions, with weight $\max\{0,\exp(\eta(D-\lambda_\sigma(L)))-1\}$. An infinite-energy list has weight zero. The total weight is positive. Choose a position uniformly from the sampled list and elect the candidate in that position. For $m=1$, elect the sole candidate.
--
--   The resulting rule $Q$ has distortion at most $3-\varepsilon_{\mathsf{dist}}$, where $\varepsilon_{\mathsf{dist}}\coloneqq7\gamma/4$. On every such election, the winner's expected social cost is at most $(3-\varepsilon_{\mathsf{dist}})\,\mathrm{OPT}_{d,\sigma}$, including when the optimum is zero. There are absolute constants $C,B>0$ and an integer $N\ge2$ with the following guarantees. For $n\ge2$ and every single-voter deletion, the Earth Mover's Distance between the two winner distributions, divided by the positive pre-deletion optimum, is at most
--   $$
--   C\min\left\{1,\frac{\log m}{n}\right\}.
--   $$
--   The distance uses the original candidate distances. For $n\ge N$, releasing a single winner is $(B(\log m)/n,1/n)$-differentially private under replacement of one voter's ranking.
-- source:
--   S. Sakaue, K. Fujii, S. Kumabe, and Y. Yoshida, “Sensitivity and Differential Privacy in Metric Voting with Distortion below Three.” Uses the simultaneous guarantees for the modified Gibbs rule in Theorems 6.2 and 7.1. https://arxiv.org/abs/2607.26388

import Definitions.hex_71.hex_af.Def_MetricVoting_CameraReady_Statements

open MetricVoting MetricVoting.Proposed
open scoped BigOperators Classical ENNReal
set_option autoImplicit false
universe v

theorem MetricVoting.Proposed.subtractedExponentialUpperBound : SubtractedExponentialUpperBound.{v} := by sorry
