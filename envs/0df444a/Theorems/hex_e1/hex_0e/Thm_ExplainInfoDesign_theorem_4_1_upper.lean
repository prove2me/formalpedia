-- Prove2me | Theorems.hex_e1.hex_0e.Thm_ExplainInfoDesign_theorem_4_1_upper
-- name    : ExplainInfoDesign.theorem_4_1_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:42.706616+00:00
-- url     : https://prove2.me/theorems/e10e518f-3a98-51a8-b507-3a4e46ed7eaf
-- title:
--   Tightness of the $1/(m+1)$ convex PoE with a continuous prior
-- statement:
--   Let $m\ge1$, $K\ge m+1$ and $\varepsilon>0$. There is an instance $\mathcal I=(F,u)$ with a continuous prior $F$ on $[0,1]^m$ (absolutely continuous with full support) and an upper semicontinuous $u:[0,1]^m\to[0,1]$ such that $\mathrm{OPT}_{\mathcal I}(K)>0$ and
--   $$\mathrm{OPT}^{\mathrm{convex}}_{\mathcal I}(K)\le\Big(\frac1{m+1}+\varepsilon\Big)\mathrm{OPT}_{\mathcal I}(K).$$
--
--   The paper proves this for a discrete prior and remarks that a similar continuous instance exists; Theorem 4.1 is stated for continuous priors.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Theorem 4.1, upper-bound part (Section 4.1.2, pp. 19-20; continuous-prior version announced on p. 19)

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem theorem_4_1_upper (m : ℕ) (hm : 1 ≤ m) (K : ℕ) (hK : m + 1 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Measure (Fin m → ℝ)) (u : (Fin m → ℝ) → ℝ),
      IsContinuousPrior (cube m) F ∧ IsUtility (cube m) u ∧ 0 < OPT F u K ∧
        OPTconvex (cube m) F u K ≤ (1 / ((m : ℝ) + 1) + ε) * OPT F u K := by sorry

end ExplainInfoDesign
