-- Prove2me | Theorems.hex_e0.hex_f5.Thm_BBDisclosure_Total_existB_devB
-- name    : BBDisclosure.Total.existB_devB
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T14:20:17.272815+00:00
-- url     : https://prove2.me/theorems/e0f506fd-8780-5263-a216-20de5091b0b2
-- title:
--   No profitable first-period deviation for firm B under BBD
-- statement:
--   Let $0<c<5/36$ and let $p^*_B$ be the symmetric BBD equilibrium price of (17),
--   $$p^*_B=\tfrac43-\frac{c(5+54c)}{3\sqrt{1+12c}}+\frac{c(5+162c)}{3\sqrt{1+108c}}.$$
--   Fix a first-period share $x\in(0,1)$, a second-period BBD equilibrium $e$ at $x$, and a second-period BBD equilibrium $e'$ at $\tfrac12$. Let $\Psi(x)=\mathrm{LHS}_{15}(e,0,x)-\mathrm{RHS}_{15}(e,0,x)$. If A charges $p^*_B$, then B's first-period price that makes $x$ the marginal consumer is $p_{b1}=p^*_B-\Psi(x)$. If this price is nonnegative, then
--   $$\big(p^*_B-\Psi(x)\big)(1-x)+\mathbb E[\pi_{b2}](x,e)\;\le\;\tfrac12\,p^*_B+\mathbb E[\pi_{b2}]\big(\tfrac12,e'\big).$$
--
--   This is the mirror image of firm A's bound: the global no-deviation condition for firm B behind (17).
--
--   **Formalization Note.** $\mathbb E[\pi_{b2}]$ is `exAnteB_BBD`.
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, §4 (pp. 8517–8519), equations (10), (15), (8), (17); the global-deviation checks behind (17) are in the paper's Online Appendix

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem existB_devB (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (e e' : BBDisclosure.Stage2.ProfileBBD) (he : BBDisclosure.Stage2.IsStage2EqBBD c x e)
    (he' : BBDisclosure.Stage2.IsStage2EqBBD c (1 / 2) e')
    (hp : 0 ≤ (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) - (lhs15 e 0 x - rhs15 e 0 x)) :
    ((4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) - (lhs15 e 0 x - rhs15 e 0 x)) * (1 - x)
        + BBDisclosure.Stage2.exAnteB_BBD c x e ≤
      (4 / 3 - c * (5 + 54 * c) / (3 * Real.sqrt (1 + 12 * c)) + c * (5 + 162 * c) / (3 * Real.sqrt (1 + 108 * c))) * (1 - 1 / 2)
        + BBDisclosure.Stage2.exAnteB_BBD c (1 / 2) e' := by sorry

end BBDisclosure.Total
