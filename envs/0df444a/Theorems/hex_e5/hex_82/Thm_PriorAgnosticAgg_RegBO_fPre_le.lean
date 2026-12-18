-- Prove2me | Theorems.hex_e5.hex_82.Thm_PriorAgnosticAgg_RegBO_fPre_le
-- name    : PriorAgnosticAgg.RegBO_fPre_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:44:16.693613+00:00
-- url     : https://prove2.me/theorems/e582ff0b-a751-5c13-b5dd-d129d7c74e3b
-- title:
--   $\mathrm{Reg}_{\Pi_{BO}}[f_{\mathrm{pre}}]\le(5\sqrt5-11)/8$
-- statement:
--   Let $f_{\mathrm{pre}}$ be the precision-weighted average scheme of Arieli, Babichenko and Smorodinsky (2018): with precision $\varphi(x)=1/(x(1-x))$,
--   $$f_{\mathrm{pre}}(x_1,x_2)=\begin{cases}\dfrac{\sqrt{\varphi(x_1)}\,x_1+\sqrt{\varphi(x_2)}\,x_2}{\sqrt{\varphi(x_1)}+\sqrt{\varphi(x_2)}}, & |x_1-x_2|>0.4,\\[2ex] \dfrac{\varphi(x_1)\,x_1+\varphi(x_2)\,x_2}{\varphi(x_1)+\varphi(x_2)}, & |x_1-x_2|\le 0.4,\end{cases}$$
--   with the boundary convention of the definition. Then over the class $\Pi_{BO}$ of Blackwell-ordered information structures, with unknown state space $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$, unknown prior, and either expert possibly the better informed,
--   $$\mathrm{Reg}_{\Pi_{BO}}[f_{\mathrm{pre}}]\;\le\;\frac{5\sqrt5-11}{8}.$$
--
--   This is the upper-bound half of Corollary 4.1. Because $f_{\mathrm{pre}}$ uses only the reported forecasts, the guarantee proved by Arieli et al. for the known state space $\{0,1\}$ carries over to unknown state spaces; with the matching lower bound it shows that $f_{\mathrm{pre}}$ is robust-optimal for Blackwell-ordered structures.
-- source:
--   Chen, Peng, Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Corollary 4.1 (p. 17), upper bound and Eq. (8); Arieli, Babichenko, Smorodinsky 2018, Robust Forecast Aggregation (arXiv:1710.02838), Theorem 1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre

universe u
namespace PriorAgnosticAgg

/-- Upper bound of Corollary 4.1 (arXiv:2604.24517v2, p. 17, via Theorem 1 of Arieli, Babichenko and
Smorodinsky 2018): the precision-weighted average scheme `f_pre` has worst-case regret at most
`(5√5 − 11)/8` over Blackwell-ordered information structures (unknown state space, either expert may be
the better informed). -/
theorem RegBO_fPre_le :
    RegBO.{u} fPre ≤ (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) := by sorry

end PriorAgnosticAgg
