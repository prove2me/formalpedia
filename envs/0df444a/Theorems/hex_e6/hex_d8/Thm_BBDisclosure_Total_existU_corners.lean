-- Prove2me | Theorems.hex_e6.hex_d8.Thm_BBDisclosure_Total_existU_corners
-- name    : BBDisclosure.Total.existU_corners
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:33:14.849496+00:00
-- url     : https://prove2.me/theorems/e6d8db85-d18d-532b-8f0b-2c155345eef9
-- title:
--   Corner deviations under uniform disclosure
-- statement:
--   Let $0<c<5/36$, let $p^*=\\tfrac23\\big(2-c+\\tfrac{c}{\\sqrt{1+27c}}\\big)$, and let $e_0,e_1,e'$ be second-period equilibria under uniform disclosure at shares $0$, $1$ and $\tfrac12$. Write $\Psi_e(y)=\mathrm{LHS}_6(e,0,y)-\mathrm{RHS}_6(e,0,y)$. Then:
--
--   1. for $y\in[\tfrac34,1)$ and every second-period equilibrium $e$ at $y$, $\Psi_e(y)\le 3-4y$;
--   2. for $y\in(0,\tfrac14]$ and every second-period equilibrium $e$ at $y$, $\Psi_e(y)\ge 1-4y$;
--   3. $\mathbb E[\pi_{a2}](0,e_0)\le \tfrac12p^*+\mathbb E[\pi_{a2}](\tfrac12,e')$;
--   4. for every $0\le p_{a1}\le p^*-1$: $p_{a1}+\mathbb E[\pi_{a2}](1,e_1)\le \tfrac12p^*+\mathbb E[\pi_{a2}](\tfrac12,e')$;
--   5. $\mathbb E[\pi_{b2}](1,e_1)\le \tfrac12p^*+\mathbb E[\pi_{b2}](\tfrac12,e')$;
--   6. for every $0\le p_{b1}\le p^*-1$: $p_{b1}+\mathbb E[\pi_{b2}](0,e_0)\le \tfrac12p^*+\mathbb E[\pi_{b2}](\tfrac12,e')$.
--
--   These are the corner cases of the global no-deviation conditions behind (9): a deviation that hands the whole market to one firm is never profitable. Items 1 and 2 bound how low a price can be while still giving the deviator the whole market.
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, §3 (pp. 8515–8517), equations (1), (6), (8), (9); the global-deviation checks behind (9) are in the paper's Online Appendix

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem existU_corners (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36)
    (e0 e1 e' : BBDisclosure.Stage2.ProfileU) (he0 : BBDisclosure.Stage2.IsStage2EqU c 0 e0)
    (he1 : BBDisclosure.Stage2.IsStage2EqU c 1 e1)
    (he' : BBDisclosure.Stage2.IsStage2EqU c (1 / 2) e') :
    (∀ y ∈ Set.Ico (3 / 4 : ℝ) 1, ∀ e : BBDisclosure.Stage2.ProfileU,
        BBDisclosure.Stage2.IsStage2EqU c y e → lhs6 e 0 y - rhs6 e 0 y ≤ 3 - 4 * y) ∧
    (∀ y ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ e : BBDisclosure.Stage2.ProfileU,
        BBDisclosure.Stage2.IsStage2EqU c y e → 1 - 4 * y ≤ lhs6 e 0 y - rhs6 e 0 y) ∧
    BBDisclosure.Stage2.exAnteA_U c 0 e0 ≤
      2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) * (1 / 2)
        + BBDisclosure.Stage2.exAnteA_U c (1 / 2) e' ∧
    (∀ pa1 : ℝ, 0 ≤ pa1 → pa1 ≤ 2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) - 1 →
      pa1 * 1 + BBDisclosure.Stage2.exAnteA_U c 1 e1 ≤
        2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) * (1 / 2)
          + BBDisclosure.Stage2.exAnteA_U c (1 / 2) e') ∧
    BBDisclosure.Stage2.exAnteB_U c 1 e1 ≤
      2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) * (1 - 1 / 2)
        + BBDisclosure.Stage2.exAnteB_U c (1 / 2) e' ∧
    (∀ pb1 : ℝ, 0 ≤ pb1 → pb1 ≤ 2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) - 1 →
      pb1 * (1 - 0) + BBDisclosure.Stage2.exAnteB_U c 0 e0 ≤
        2 / 3 * (2 - c + c / Real.sqrt (1 + 27 * c)) * (1 - 1 / 2)
          + BBDisclosure.Stage2.exAnteB_U c (1 / 2) e') := by sorry

end BBDisclosure.Total
