-- Prove2me | Theorems.hex_e0.hex_c1.Thm_IncentInfoAcq_affine_perturbation
-- name    : IncentInfoAcq.affine_perturbation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:37:46.260087+00:00
-- url     : https://prove2.me/theorems/e0c17134-9736-5fb2-bd04-f9e2d44f1eb8
-- title:
--   An elasticity reversal gives a profitable annulus perturbation
-- statement:
--   Fix a cutoff $r>0$ where the signal density has strictly negative derivative. Suppose positive-density points $0\le x<r\le y$ satisfy $\eta(x)>\eta(y)$. Let $G(r)=2\Phi(r)-1$, $H(r)=2r\varphi(r)$ and take the well-posed affine cost
--   $$c(\mu)=G(r)+H(r)(\mu-1).$$
--   There exists an admissible transfer inducing precision strictly greater than one. This perturbation supplies the strict improvement used in the necessity argument of Lemma 8.
-- source:
--   Fan Wu, Incentivizing Information Acquisition, https://arxiv.org/pdf/2410.13978v5, Appendix C, Lemma 8 pp. 51–52, equation (18); calibrated cost as in pp. 54–55.

import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
open IncentInfoAcq MeasureTheory Set Filter Topology

theorem IncentInfoAcq.affine_perturbation (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (r x y : ℝ) (hr : 0 < r)
    (hx : 0 ≤ x) (hxr : x < r) (hry : r ≤ y) (hpx : 0 < ϕ x) (hpy : 0 < ϕ y)
    (heta : etaReal ϕ y < etaReal ϕ x) (hder : deriv ϕ r < 0)
    (c : ℝ → ℝ) (hc : ∀ μ, c μ = 2*r*ϕ r*(μ-1) + (2*cdf ϕ r-1))
    (hw : WellPosed ϕ c) : ∃ t, IsAdmissible t ∧ 1 < inducedPrecision ϕ c t := by sorry
