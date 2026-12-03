-- Prove2me | Theorems.hex_de.hex_91.Thm_almost_nav_theorem3_linear_size
-- name    : almost_nav_theorem3_linear_size
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:33.166661+00:00
-- url     : https://prove2.me/theorems/de9102ce-6132-5010-8f2a-d14fc6f52df3
-- title:
--   Theorem 3: linear-size $\gamma$-almost navigable graphs (unique distances)
-- statement:
--   Let $P$ be a finite set of $n$ points and $d$ a distance with $d(p,p)=0$, $d(p,r)>0$ for $p\neq r$, and **unique distances**: for each $r$, the map $x \mapsto d(x,r)$ is injective. For every $\gamma\in[0,1)$ there is a loop-free $\gamma$-almost navigable graph $G=(P,E)$ with
--
--   $$|E| \le \frac{4}{1-\gamma}\, n,$$
--
--   i.e. average out-degree at most $4/(1-\gamma)$.
--
--   This contrasts with fully navigable graphs, which need $\Theta(n^{3/2})$ edges in the worst case.
--
--   **Formalization Note** The paper states Theorem 3 for an arbitrary distance function. That version is false when distances have ties (see `almost_nav_theorem3_fails_with_ties`); the unique-distances hypothesis makes the clique-peeling argument valid. The weak-progress variant `almost_nav_theorem3_weak_progress` holds for every distance.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Section 1.2 and 2.1, Theorem 3

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem almost_nav_theorem3_linear_size {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hd : IsDistance d) (hinj : ∀ r, Function.Injective fun x => d x r)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ G : Graph V, (∀ v, v ∉ G v) ∧ IsAlmostNavigable d G γ ∧
      (numEdges G : ℝ) ≤ 4 / (1 - γ) * (Fintype.card V : ℝ) := by
  sorry
