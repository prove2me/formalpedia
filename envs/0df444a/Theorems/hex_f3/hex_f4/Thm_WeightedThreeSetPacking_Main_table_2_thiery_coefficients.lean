-- Prove2me | Theorems.hex_f3.hex_f4.Thm_WeightedThreeSetPacking_Main_table_2_thiery_coefficients
-- name    : WeightedThreeSetPacking.Main.table_2_thiery_coefficients
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:43:20.831667+00:00
-- url     : https://prove2.me/theorems/f3f4cfb5-8737-4bd8-830c-e2c9d108a2d6
-- title:
--   Table 2: Thiery's root and pendant coefficients exceed $c$
-- statement:
--   Let $a=5433/10000$, $c=773/1250$, $\kappa_0=a^{1/4}$, $\kappa_1=a^{1/2}$, and $r(t)=\rho_3(1-t)$ where $\rho_3(\varepsilon)=3\varepsilon-\frac{\varepsilon}{1-\varepsilon}$. Then each of the five structural coefficients of Thiery's analysis specialised to $L=3$, $\ell=7$ strictly exceeds $c$:
--
--   $$\chi^{(7)}_{-1}=\tfrac67\kappa_0^2,\qquad \chi^{(7)}_{0}=r(\kappa_0)+\tfrac67\kappa_0^5,\qquad \chi^{(7)}_{1}=r(\kappa_1)+\tfrac67\kappa_1^5,$$
--
--   $$\nu_0=r(\kappa_0)+\kappa_0^5\bigl[1-\kappa_0^2(1-\kappa_0)\bigr],\qquad \nu_1=r(\kappa_1)+\kappa_1^5\bigl[1-\kappa_1^2(1-\kappa_1)\bigr].$$
--
--   These are the first five rows of Table 2: the first-layer root, the two ordinary roots and the two pendant coefficients. The smallest margin is $\chi^{(7)}_1-c>1.33\cdot10^{-4}$, so the comparison needs certified bounds on the radicals (Appendix B).
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, Table 2 (p. 14, first five rows) and Appendix B; Thiery, PhD thesis (QMUL 2023), Lemmas 3.5.1, 3.5.2, 3.6.1

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

namespace WeightedThreeSetPacking.Main

theorem table_2_thiery_coefficients :
    c < 6 / 7 * kappa 0 ^ 2 ∧
    c < rho (1 - kappa 0) + 6 / 7 * kappa 0 ^ 5 ∧
    c < rho (1 - kappa 1) + 6 / 7 * kappa 1 ^ 5 ∧
    c < rho (1 - kappa 0) + kappa 0 ^ 5 * (1 - kappa 0 ^ 2 * (1 - kappa 0)) ∧
    c < rho (1 - kappa 1) + kappa 1 ^ 5 * (1 - kappa 1 ^ 2 * (1 - kappa 1)) := by sorry

end WeightedThreeSetPacking.Main
