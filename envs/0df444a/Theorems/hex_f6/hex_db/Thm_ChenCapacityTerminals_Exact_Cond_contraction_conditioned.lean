-- Prove2me | Theorems.hex_f6.hex_db.Thm_ChenCapacityTerminals_Exact_Cond_contraction_conditioned
-- name    : ChenCapacityTerminals.Exact.Cond.contraction_conditioned
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:19:25.984231+00:00
-- url     : https://prove2.me/theorems/f6db328a-b766-4004-82f3-a79a69cd7bef
-- title:
--   Corollary 4.1: contracting $P_d\cup\{r\}$ (and more) keeps cut values and gives rate $L/(C_dt)$
-- statement:
--   This is the conditioning statement of Corollary 4.1: "If $L\le\lambda$, identifying $P_d\cup\{r\}$ and any further vertices to a common root yields a graph conditioned for the surviving original masses at rate $\eta_d$ … Every remaining sink side has exactly its original capacity."
--
--   Let $N$ be the nonroot vertices, $q\notin N$ the contracted root, and $b(v)\ge1+\deg^-(v)$ the integer masses. Suppose inequality (2) of Theorem 2.1 holds for the terminal set $P$:
--   $$b(X)\le\frac{C_d\,t\,f(X)}{L}\qquad\text{for every }X\subseteq N\text{ disjoint from }P,$$
--   where $L>0$ and $C_dt>0$. Let $A\supseteq P$ be any pinned set. In the graph where $A$ and the root are identified to $q$ (the restriction to $N\setminus A$):
--   1. every remaining sink side $X\subseteq N\setminus A$ has exactly its original entering capacity;
--   2. the contracted graph is conditioned at rate $\eta=L/(C_dt)$: $\eta\,b(X)\le f(X)$ for all $X\subseteq N\setminus A$.
--
--   With $t=t_d$ this is the rate $\eta_d=L/(4d(3+\lceil\log_2n\rceil)t_d)$ of Corollary 4.1.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, Corollary 4.1 and its proof: 'Apply (2) to every set avoiding Pd and r. Contraction to the root only removes candidate sets; it changes neither the entering weights nor the masses of those that remain.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Cond

open Finset in
theorem contraction_conditioned {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (q : V) (N P A : Finset V) (hqN : q ∉ N) (hPA : P ⊆ A) (b : V → ℕ)
    (hb : ∀ v ∈ N, 1 + (arcs.filter fun e => hd e = v).card ≤ b v)
    (L Cd t : ℝ) (hL : 0 < L) (hCt : 0 < Cd * t)
    -- inequality (2) of Theorem 2.1 for every nonroot set avoiding the terminals P
    (h2 : ∀ X ⊆ N, Disjoint X P →
      (X.sum fun v => (b v : ℝ)) ≤ Cd * t *
        (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) / L) :
    -- contracting A ⊇ P (and the root) to q: every remaining sink side keeps its capacity ...
    (∀ X ⊆ N \ A,
      ((arcs.filter fun e => hd e ∈ N \ A).sum fun e =>
          if (if tl e ∈ N \ A then tl e else q) ∉ X ∧ hd e ∈ X then c e else 0) =
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ∧
    -- ... and the contracted graph is conditioned at rate η = L / (Cd t)
    (∀ X ⊆ N \ A, L / (Cd * t) * (X.sum fun v => (b v : ℝ)) ≤
      (arcs.filter fun e => hd e ∈ N \ A).sum fun e =>
        if (if tl e ∈ N \ A then tl e else q) ∉ X ∧ hd e ∈ X then c e else 0) := by sorry

end ChenCapacityTerminals.Exact.Cond
