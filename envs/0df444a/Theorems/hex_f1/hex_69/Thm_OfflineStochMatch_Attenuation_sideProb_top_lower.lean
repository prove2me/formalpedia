-- Prove2me | Theorems.hex_f1.hex_69.Thm_OfflineStochMatch_Attenuation_sideProb_top_lower
-- name    : OfflineStochMatch.Attenuation.sideProb_top_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:51:18.631305+00:00
-- url     : https://prove2.me/theorems/f169bddf-8fe3-57c7-9a16-16c1da9e4953
-- title:
--   Lemma 3 for fractional $p$: with infinite patience, $\mathrm{sideProb}_r(x)\ge e^{-x\sum_{f\in E(r)}p_fy_f}$
-- statement:
--   Let $G=(V,E)$ be a finite graph, $e$ an edge, $r$ a vertex, and $E(r)=\delta(r)\setminus\{e\}$. Let $p_f,y_f\in[0,1]$ for every edge $f$, and let $\tilde a$ be either the exponential attenuation $\tilde a(z)=e^{-z/2}$ or the linear attenuation $\tilde a(z)=1-z/2$, with $a_f=\tilde a(p_fy_f)$. Suppose the patience of $r$ is infinite, $t_r=\infty$. Then for every $x\in[0,1]$,
--
--   $$\mathrm{sideProb}_r(x)\;\ge\;\exp\Bigl(-x\sum_{f\in E(r)}p_fy_f\Bigr).$$
--
--   With $t_r=\infty$ the patience condition of the one-sided relaxed event is vacuous. The event then only asks that no edge of $E(r)$ arriving before $e$ is probed successfully, so
--
--   $$\mathrm{sideProb}_r(x)=\prod_{f\in E(r)}\bigl(1-x\,z_f\,\tilde a(z_f)\bigr),\qquad z_f=p_fy_f.$$
--
--   Each factor is at least $e^{-xz_f}$. This is the content of Lemma 3 of the paper, here for fractional $p_f$: a fractional edge can only fail to be matched, which does not hurt when the patience is infinite.
--
--   Together with the LP constraint $\sum_{f\in\delta(r)}p_fy_f\le1$, this gives $\mathrm{sideProb}_r(x)\ge e^{-x(1-p_ey_e)}$. That is the bound used for an infinite-patience endpoint when lower bounding the relaxed safe probability.
--
--   **Formalization Note.** $\mathrm{sideProb}$ is the one-sided relaxed probability of the SideProb definition file, and $t_r=\top$ in $\mathbb N_\infty$.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2 pp. 11, Lemma 3 (and the display before it), applied to an endpoint r with t_r = ∞ and without the reduction p_f ∈ {0,1} of Lemma 2

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb

namespace OfflineStochMatch.Attenuation

theorem sideProb_top_lower {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1/2) ∨ aT = linAtt (1/2)) (e : E) (r : V) (ht : t r = ⊤)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-(x * ∑ f ∈ otherIncident G e r, p f * y f)) ≤ sideProb G p t y aT e r x := by sorry

end OfflineStochMatch.Attenuation
