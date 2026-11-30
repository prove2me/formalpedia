-- Prove2me | Theorems.hex_ed.hex_58.Thm_ChenCapacityTerminals_Exact_Sched_conditioning_ratio_bounds
-- name    : ChenCapacityTerminals.Exact.Sched.conditioning_ratio_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:18:57.405908+00:00
-- url     : https://prove2.me/theorems/ed58fdb6-7f08-54cb-a1d0-acc1593ef003
-- title:
--   Corollary 4.2: $R\ge b(S)$ for an optimal side $S$, and $1\le R\le b(V\setminus r)$
-- statement:
--   These are the bounds on the instance parameter $R$ of Corollary 4.2 (an adaptive bound when the input is already conditioned).
--
--   For a positive rooted instance with rooted minimum cut $\lambda>0$, nonroot masses $b(v)\ge1$, and entering-capacity function $f$, define
--   $$R=\max_{\emptyset\ne X\subseteq V\setminus\{r\}}\frac{\lambda\,b(X)}{f(X)} .$$
--   Let $N$ be the set of nonroots. Then:
--
--   1. every optimal sink side $S$ (nonempty, avoiding $r$, with $f(S)=\lambda$) forces $R\ge b(S)$;
--   2. if an optimal side exists, then
--   $$1\le R\le b(N) .$$
--   With $b(v)=1+\deg^-(v)$ we have $b(N)\le M$, which gives the range $1\le R\le M$ used to bound the geometric budgets.
--
--   In the paper: "since $1\le R\le M$, the geometric budgets have the claimed total size", and "An optimal sink side of mass $b(S)$ forces $R\ge b(S)$."
--
--   **Formalization Note.** $R$ appears through two hypotheses: it is an upper bound of all the ratios, and it equals one of them.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.2, Corollary 4.2 and its proof: 'since 1 ≤ R ≤ M, the geometric budgets have the claimed total size' and 'An optimal sink side of mass b(S) forces R ≥ b(S).'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

open Finset in
theorem conditioning_ratio_bounds {V : Type} [DecidableEq V] (r : V) (N : Finset V) (f : Finset V → ℝ)
    (b : V → ℝ) (hb : ∀ v, 1 ≤ b v) (lam R : ℝ) (hlam : 0 < lam)
    -- N contains every nonroot side
    (hN : ∀ X : Finset V, r ∉ X → X ⊆ N)
    -- lam is the rooted minimum cut value
    (hopt : ∀ X : Finset V, r ∉ X → X.Nonempty → lam ≤ f X)
    -- R = max over nonempty rooted sides of lam b(X) / f(X)
    (hRub : ∀ X : Finset V, r ∉ X → X.Nonempty → lam * X.sum b / f X ≤ R)
    (hRatt : ∃ X : Finset V, r ∉ X ∧ X.Nonempty ∧ R = lam * X.sum b / f X) :
    -- an optimal sink side S forces R ≥ b(S)
    (∀ S : Finset V, r ∉ S → S.Nonempty → f S = lam → S.sum b ≤ R) ∧
    -- R ≥ 1 and R ≤ b(N) (so 1 ≤ R ≤ M when b(N) ≤ M)
    ((∃ S : Finset V, r ∉ S ∧ S.Nonempty ∧ f S = lam) → 1 ≤ R ∧ R ≤ N.sum b) := by sorry

end ChenCapacityTerminals.Exact.Sched
