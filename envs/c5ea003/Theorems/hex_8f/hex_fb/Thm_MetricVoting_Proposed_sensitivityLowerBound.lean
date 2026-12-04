-- Prove2me | Theorems.hex_8f.hex_fb.Thm_MetricVoting_Proposed_sensitivityLowerBound
-- name    : MetricVoting.Proposed.sensitivityLowerBound
-- status  : Proved
-- author  : @ssakaue
-- created : 2026-12-04T07:31:54.031774+00:00
-- url     : https://prove2.me/theorems/8ffb07ab-489a-59a4-ac10-c96c51cfb293
-- title:
--   Worst-case deletion sensitivity of voting rules with distortion below three
-- statement:
--   For each $0<\alpha\le2$, there are a constant $c_\alpha>0$ and an integer $M_\alpha$ with the following property. Fix any set of $m\ge M_\alpha$ candidates. Suppose an ordinal voting rule $G$ on this set has distortion at most $3-\alpha$ for every finite nonempty voter set. Thus, for every profile of strict rankings and every consistent pseudometric, the expected mean distance from the voters to the winner is at most $3-\alpha$ times the minimum mean distance to a candidate.
--
--   For every $n\ge2$, its worst-case deletion sensitivity on voters labeled $1,\ldots,n$ is at least
--   $$
--   c_\alpha\min\left\{1,\frac{\log m}{n}\right\}.
--   $$
--   This sensitivity is the supremum, over profiles, consistent pseudometrics with positive optimum, and voters to delete, of the Earth Mover's Distance between the original and reduced winner distributions divided by the original optimum. The remaining voters keep their labels, and transport uses the original candidate distances.
-- source:
--   S. Sakaue, K. Fujii, S. Kumabe, and Y. Yoshida, “Sensitivity and Differential Privacy in Metric Voting with Distortion below Three.” Uses the fixed-distortion argument of Theorem E.7 (Deletion Sensitivity Lower Bound). https://arxiv.org/abs/2607.26388

import Definitions.hex_71.hex_af.Def_MetricVoting_CameraReady_Statements

open MetricVoting MetricVoting.Proposed
open scoped BigOperators Classical ENNReal
set_option autoImplicit false
universe v

theorem MetricVoting.Proposed.sensitivityLowerBound : SensitivityLowerBound.{v} := by sorry
