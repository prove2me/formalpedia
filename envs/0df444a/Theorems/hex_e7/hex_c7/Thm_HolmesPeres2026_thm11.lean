-- Prove2me | Theorems.hex_e7.hex_c7.Thm_HolmesPeres2026_thm11
-- name    : HolmesPeres2026.thm11
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:32:08.599536+00:00
-- url     : https://prove2.me/theorems/e7c7ad30-ffb5-557d-84e5-5d020d3d709c
-- title:
--   Theorem 1.1: $q\mapsto E_x[\tau_L(q)]$ is strictly decreasing on $(0,1]$
-- statement:
--   Let $P$ be an irreducible transition matrix on a finite set $V$ with $|V|\ge2$. Let $L\in\mathbb N^V$ with all $L_v\ge1$. Then for every $x\in V$ the map $q\mapsto E_x[\tau_L(q)]$ for the lazy chain $P_q=(1-q)I+qP$ is strictly decreasing on $(0,1]$, and so is $q\mapsto\max_{x\in V}E_x[\tau_L(q)]$.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Theorem 1.1

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem thm11 {V : Type*} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (hP : IsStochastic P) (hirr : IsIrreducible P)
    (hV : 2 ≤ Fintype.card V)
    (L : V → ℕ) (hL : ∀ v, 1 ≤ L v) :
    (∀ x, StrictAntiOn (fun q => expCover (lazy P q) x L) (Set.Ioc 0 1)) ∧
      StrictAntiOn (fun q => ⨆ x, expCover (lazy P q) x L) (Set.Ioc 0 1) := by sorry

end HolmesPeres2026
