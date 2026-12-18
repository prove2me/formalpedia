-- Prove2me | Theorems.hex_f0.hex_f8.Thm_ExplainInfoDesign_theorem_3_2_upper
-- name    : ExplainInfoDesign.theorem_3_2_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:47.25017+00:00
-- url     : https://prove2.me/theorems/f0f8cb63-2b22-546d-83a6-f1445d7f6445
-- title:
--   Uniform prior: the $2/3$ bound is attained
-- statement:
--   There is an upper semicontinuous $u:[0,1]\to[0,1]$ such that, with $F=\mathrm{Uniform}[0,1]$, for all $K\ge2$ and $K'\ge3$
--   $$\mathrm{OPT}_{\mathcal I}(K)>0\quad\text{and}\quad\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K')\le\frac23\,\mathrm{OPT}_{\mathcal I}(K).$$
--
--   The instance is Example 2.1: $u=1$ at $1/3$ and $2/3$ and $u=0$ elsewhere.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Theorem 3.2, second part (p. 12), Examples 2.1 and 2.2 (pp. 8-10)

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem theorem_3_2_upper : ∃ u : ℝ → ℝ, IsUtility stateInterval u ∧ ∀ K K' : ℕ, 2 ≤ K → 3 ≤ K' →
    0 < OPT unifUnit u K ∧ OPTpart unifUnit u K' ≤ (2 / 3 : ℝ) * OPT unifUnit u K := by sorry

end ExplainInfoDesign
