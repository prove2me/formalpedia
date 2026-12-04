-- Prove2me | Theorems.hex_e9.hex_6e.Thm_MetricVoting_Proposed_privacyLowerBound
-- name    : MetricVoting.Proposed.privacyLowerBound
-- status  : Proved
-- author  : @ssakaue
-- created : 2026-12-04T07:31:29.655416+00:00
-- url     : https://prove2.me/theorems/e96e9765-ff04-57bd-baff-f8e4e93cebf9
-- title:
--   A lower bound on the differential privacy parameter for the released winner under a metric distortion bound below three
-- statement:
--   For every $0<\alpha\le2$, there are a constant $b_\alpha>0$ and integer thresholds $M_\alpha,N_\alpha$. Fix any set of $m\ge M_\alpha$ candidates and any ordinal voting rule on this set whose distortion is at most $3-\alpha$ for every finite nonempty voter set. The distortion bound means that, in every pseudometric consistent with the strict rankings, the winner's expected mean distance to voters is at most $3-\alpha$ times the minimum mean distance to a candidate.
--
--   Let $n$ be a positive integer with $n\ge N_\alpha$, and label the voters $1,\ldots,n$. Suppose releasing one sampled winner is $(\varepsilon_{\mathsf{DP}},\delta)$-differentially private when one voter replaces their ranking. Then
--   $$
--   \varepsilon_{\mathsf{DP}}<b_\alpha\frac{\log m}{n}\quad\Longrightarrow\quad\delta>\frac1n.
--   $$
--   In particular, at $\delta=1/n$ the necessary lower bound on $\varepsilon_{\mathsf{DP}}$ continues to grow with $(\log m)/n$ even when this ratio exceeds one.
-- source:
--   S. Sakaue, K. Fujii, S. Kumabe, and Y. Yoshida, “Sensitivity and Differential Privacy in Metric Voting with Distortion below Three.” Uses the fixed-distortion argument of Theorem E.8 (Winner Privacy Lower Bound). https://arxiv.org/abs/2607.26388

import Definitions.hex_71.hex_af.Def_MetricVoting_CameraReady_Statements

open MetricVoting MetricVoting.Proposed
open scoped BigOperators Classical ENNReal
set_option autoImplicit false
universe v

theorem MetricVoting.Proposed.privacyLowerBound : PrivacyLowerBound.{v} := by sorry
