-- Prove2me | Theorems.hex_e0.hex_02.Thm_DirectedGlobalMincut_Sampling_iterated_one_respect_lower_bound
-- name    : DirectedGlobalMincut.Sampling.iterated_one_respect_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:56:09.606503+00:00
-- url     : https://prove2.me/theorems/e00226cb-354e-5d1d-b289-e380a0a6e804
-- title:
--   $\Pr[T_t\ 1\text{-respects } S]\ge 2-q(\delta^-(S))-2^{-t}(n-1)$
-- statement:
--   A lower bound on the probability of $1$-respecting any rooted cut after $t$ rounds of marginal contraction.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and root $r$, and let $q:E\to\mathbb R_{\ge0}$. Let $\kappa$ be a Markov kernel that maps $r$-arborescences to distributions over $r$-arborescences and satisfies
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]\le\frac{\mathbf 1_T+q}{2}$$
--   (Lemma 2.2). Start from an $r$-arborescence $T_0$ and let $T_t$ be the arborescence after $t$ rounds. Then for every rooted cut $S$ (that is, $S\neq\emptyset$ and $r\notin S$),
--   $$\Pr\big[\,|T_t\cap\delta^-(S)|=1\,\big]\ \ge\ 2-q(\delta^-(S))-2^{-t}(n-1).$$
--
--   This is the core estimate of the proof of Theorem 1.1, stated for an arbitrary rooted cut rather than only a rooted minimum cut. With $q=w/L$, $\lambda<4L/3$ and $2^t\ge16n$, every rooted cut of weight below $4L/3$, and in particular every rooted minimum cut, is $1$-respected with probability greater than $1/2$.
--
--   **Formalization Note** The law of $T_t$ is the $t$-fold iterate of $\mu\mapsto\mu.\mathrm{bind}\,\kappa$ applied to the point mass at $T_0$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1 (p. 3): E[X] <= q(delta^-(S*)) + 2^-t (n-1) and, since X >= 1 is an integer, E[X] >= 2 - Pr[X = 1]; stated for an arbitrary rooted cut; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem iterated_one_respect_lower_bound {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n))
    (hS : IsRootedCut r S) :
    2 - ∑ e ∈ G.enteringArcs S, q e - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
      ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
        (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
