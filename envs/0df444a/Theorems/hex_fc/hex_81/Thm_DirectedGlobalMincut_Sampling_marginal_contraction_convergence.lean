-- Prove2me | Theorems.hex_fc.hex_81.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_convergence
-- name    : DirectedGlobalMincut.Sampling.marginal_contraction_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:29:17.097128+00:00
-- url     : https://prove2.me/theorems/fc81f5c5-fcc0-5e17-a584-1f0d8e7153f4
-- title:
--   Iterated marginal contraction: $|\Pr[e\in T_t]-x_e|\le2^{-t}$
-- statement:
--   Iterated marginal contraction toward a point of the arborescence polytope converges geometrically.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and let $x\in\mathcal A_r$. There is a sampling rule $T\mapsto T'$ (a Markov kernel on edge sets) that maps every spanning $r$-arborescence to a random spanning $r$-arborescence and has the following property. Run it for $t$ rounds from any arborescence $T_0$, and let $p_t(e)=\Pr[e\in T_t]$. Then for every arc $e$:
--
--   1. $|p_t(e)-x(e)|\le2^{-t}$ for all $t\ge0$;
--   2. $p_t(e)\to x(e)$ as $t\to\infty$.
--
--   The rule is Algorithm 1 driven by $h=x$. Each round then satisfies Lemma 2.2 with equality, $\mathbb E[\mathbf 1_{T'}\mid T]=(\mathbf 1_T+x)/2$, so the deviation of the inclusion probabilities from $x$ halves in every round:
--   $$p_t-x=2^{-t}(\mathbf 1_{T_0}-x).$$
--   This is the exact version of the bound $p_t\le(1-2^{-t})q+2^{-t}\mathbf 1_{T_0}$ in the proof of Theorem 1.1.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 ('Each update halves the excess of the inclusion probabilities above q', p. 2) and the bound p_t <= (1 - 2^{-t}) q + 2^{-t} 1_{T_0} in the proof of Theorem 1.1 (p. 3), in the exact case q = x in A_r: the inclusion probabilities converge to x at rate 2^{-t}; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem marginal_contraction_convergence {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      ∀ T₀, IsTree G r T₀ → ∀ e,
        (∀ t : ℕ, |∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e - x e|
          ≤ (2 : ℝ)⁻¹ ^ t) ∧
        Filter.Tendsto (fun t : ℕ =>
          ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e)
          Filter.atTop (nhds (x e)) := by sorry

end DirectedGlobalMincut.Sampling
