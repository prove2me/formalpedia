-- Prove2me | Theorems.hex_fa.hex_e7.Thm_DirectedGlobalMincut_Sampling_global_tree_sampling
-- name    : DirectedGlobalMincut.Sampling.global_tree_sampling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:49:56.858289+00:00
-- url     : https://prove2.me/theorems/fae702b0-84f0-50e1-a4ab-e2d7c55055e5
-- title:
--   Global cuts: out- and in-arborescence distributions $1$-respect every cut w.p. $\ge 2-w(\delta^{in}(S))/L$
-- statement:
--   Tree sampling for directed **global** cuts.
--
--   Let $G$ be a directed graph with a fixed vertex $r$ and nonnegative real arc weights $w$, and let $G^{\mathrm{rev}}$ be its reversal. Suppose every global cut $S$ (nonempty, $S\ne V$) has weight $w(\delta^{\mathrm{in}}_G(S))\ge\lambda>0$, and let $0<L\le\lambda$. Then there are two finite probability distributions:
--
--   - $(c^1_i,U^1_i)$ on spanning out-arborescences of $G$ rooted at $r$;
--   - $(c^2_i,U^2_i)$ on spanning out-arborescences of $G^{\mathrm{rev}}$ rooted at $r$, i.e. in-arborescences of $G$.
--
--   For every global cut $S$:
--
--   1. if $r\notin S$, a tree from the first distribution $1$-respects $S$ in $G$ with probability at least $2-w(\delta^{\mathrm{in}}_G(S))/L$;
--   2. if $r\in S$, a tree from the second distribution $1$-respects $V\setminus S$ in $G^{\mathrm{rev}}$ with probability at least $2-w(\delta^{\mathrm{in}}_G(S))/L$.
--
--   This combines the two halves of the reduction behind Theorem 1.1. A global minimum cut either avoids $r$, and is then a rooted cut of $G$, or contains $r$, and its complement is then a rooted cut of $G^{\mathrm{rev}}$ of the same weight. In either case a sampled tree $1$-respects it with probability above $2/3$ when $L\le\lambda<\frac43L$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Theorem 1.1 and Section 2, pp. 1-3: the global minimum cut is found via rooted cuts at a fixed root r in G and in its reversal; combined with the tree-sampling guarantee (existential, real weights) for every global cut; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_tree_sampling {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hL : L ≤ lam) :
    ∃ (k₁ : ℕ) (c₁ : Fin k₁ → ℝ) (U₁ : Fin k₁ → Finset (Fin m))
      (k₂ : ℕ) (c₂ : Fin k₂ → ℝ) (U₂ : Fin k₂ → Finset (Fin m)),
      (∀ i, 0 ≤ c₁ i) ∧ ∑ i, c₁ i = 1 ∧ (∀ i, IsTree G r (U₁ i)) ∧
      (∀ i, 0 ≤ c₂ i) ∧ ∑ i, c₂ i = 1 ∧ (∀ i, IsTree (reverseGraph G) r (U₂ i)) ∧
      ∀ S, IsCut S →
        (r ∉ S → 2 - (∑ e ∈ G.enteringArcs S, w e) / L ≤
          ∑ i, c₁ i * (if OneRespects G (U₁ i) S then 1 else 0)) ∧
        (r ∈ S → 2 - (∑ e ∈ G.enteringArcs S, w e) / L ≤
          ∑ i, c₂ i * (if OneRespects (reverseGraph G) (U₂ i) (Finset.univ \ S) then 1 else 0)) := by sorry

end DirectedGlobalMincut.Sampling
