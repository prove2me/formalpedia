-- Prove2me | Theorems.hex_dd.hex_98.Thm_ChenCapacityTerminals_Exact_Cor42_ratio_attained_between_one_and_size
-- name    : ChenCapacityTerminals.Exact.Cor42.ratio_attained_between_one_and_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:20:51.547681+00:00
-- url     : https://prove2.me/theorems/dd98ca6d-83f2-47fa-b2eb-07e263632be3
-- title:
--   Corollary 4.2: the ratio $R=\max\lambda b(X)/f(X)$ is attained and $1\le R\le M$
-- statement:
--   This is the parameter range used in the proof of Corollary 4.2 of the source. The corollary defines
--   $$
--   R=\max_{\emptyset\ne X\subseteq V\setminus\{r\}}\frac{\lambda\,b(X)}{f(X)},\qquad b(v)=1+\deg^-(v),
--   $$
--   and its proof uses "since $1\le R\le M$, the geometric budgets have the claimed total size", where $M=m+n$ (Section 4: "Set $M=m+n$").
--
--   Let $G$ be a directed network on $V$ with $n$ vertices, $m$ arc records and cut function $f$, and fix a root $r$. Let $S$ be an optimal rooted sink side, with value $\lambda=f(S)>0$. Put $b(v)=1+\deg^-(v)$, where $\deg^-(v)$ counts the arc records with head $v$, and $b(X)=\sum_{v\in X}b(v)$. Then:
--   1. the maximum defining $R$ is attained by some rooted sink side;
--   2. every ratio satisfies $\lambda\,b(X)/f(X)\le n+m=M$, so $R\le M$;
--   3. the ratio at $S$ equals $b(S)\ge1$, so $R\ge1$.
--
--   These are the bounds that make the doubling budgets $p=1,2,4,\dots$ of Corollary 4.2 stop within $O(\log M)$ rounds.
--
--   **Formalization Note.** $M$ is `G.size` $=|V|+$ the number of arc records, $\deg^-$ is `indegree`, and $b(X)$ is `mass b X`. No validity hypothesis is needed.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Corollary 4.2 (definition of R with b(v) = 1 + deg^-(v)) and its proof ('since 1 <= R <= M, the geometric budgets have the claimed total size'); Section 4 ('Set M = m + n').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cor42

theorem ratio_attained_between_one_and_size (G : Network) (r : ℕ) (S : Finset ℕ) (hS : OptimalRoot G r S)
    (hpos : 0 < cut G S) :
    -- masses b(v) = 1 + deg⁻(v); λ = f(S) is the rooted optimum
    let b : ℕ → ℕ := fun v => 1 + indegree G v
    -- the maximum R of λ b(X) / f(X) over rooted sides is attained ...
    (∃ X, RootSide G r X ∧ ∀ Y, RootSide G r Y →
      cut G S * (mass b Y : ℝ) / cut G Y ≤ cut G S * (mass b X : ℝ) / cut G X) ∧
    -- ... every ratio is at most M = n + m (so R ≤ M) ...
    (∀ X, RootSide G r X → cut G S * (mass b X : ℝ) / cut G X ≤ G.size) ∧
    -- ... and the ratio at the optimum S is at least 1 (so R ≥ 1)
    1 ≤ cut G S * (mass b S : ℝ) / cut G S := by sorry

end ChenCapacityTerminals.Exact.Cor42
