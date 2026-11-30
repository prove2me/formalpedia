-- Prove2me | Theorems.hex_f3.hex_85.Thm_SPGT_S16_crst_16_2
-- name    : SPGT.S16.crst_16_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:46:06.02444+00:00
-- url     : https://prove2.me/theorems/f385dc12-b5f4-5038-9239-baa870502f13
-- title:
--   CRST 16.2: a connected set attaching to a wheel
-- statement:
--   Let $G\in F_6$ and let $(C,Y)$ be a wheel in $G$. Let $F\subseteq V(G)\setminus(V(C)\cup Y)$ be connected such that no vertex of $F$ is $Y$-complete, and let $X\subseteq V(C)$ be the set of attachments of $F$ in $C$ (vertices of $C$ with a neighbour in $F$). Suppose that $X$ contains two vertices of opposite wheel-parity, and also two nonadjacent vertices. Then either
--
--   1. there is $v\in F$ such that $(C,Y\cup\{v\})$ is a wheel; or
--   2. there is $v\in F$ with at least four neighbours in $C$, and a 3-vertex path $p_1$-$p_2$-$p_3$ of $C$ with $p_1,p_2,p_3$ all $(Y\cup\{v\})$-complete, such that every other neighbour of $v$ in $C$ has the same wheel-parity as $p_1$; or
--   3. the vertices of $C$ can be numbered $p_1,\dots,p_n$ in order so that $p_1,p_2,p_3$ are $Y$-complete and there is an induced path $p_1$-$f_1$-$\cdots$-$f_k$-$p_3$ ($k\ge1$) with $f_1,\dots,f_k\in F$ and no edges between $\{f_1,\dots,f_k\}$ and $\{p_4,\dots,p_n\}$.
--
--   **Formalization Note.** The rim $C$ is a cyclically listed hole; positions are read modulo $|C|$, `RimEdgeComplete`, `arcCount`, `SameWheelParity` and `IsWheel` are from the definition file `SPGT_S16_Wheel`, and $F_6$, odd wheels are from `SPGT_Core`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, §16, p. 169, Theorem 16.2

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_16_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y) (F : Set V)
    (hFC : ∀ f ∈ F, f ∉ cl) (hFY : ∀ f ∈ F, f ∉ Y) (hFc : IsConnectedSet G F)
    (hFn : ∀ f ∈ F, ¬ IsCompleteTo G f Y)
    (hopp : ∃ u ∈ cl, ∃ w ∈ cl, (∃ f ∈ F, G.Adj f u) ∧ (∃ f ∈ F, G.Adj f w) ∧
      ¬ SameWheelParity G cl Y u w)
    (hnonadj : ∃ u ∈ cl, ∃ w ∈ cl, (∃ f ∈ F, G.Adj f u) ∧ (∃ f ∈ F, G.Adj f w) ∧
      u ≠ w ∧ ¬ G.Adj u w) :
    (∃ v ∈ F, IsWheel G cl (insert v Y)) ∨
    (∃ v ∈ F, 4 ≤ {u | u ∈ cl ∧ G.Adj v u}.ncard ∧ ∃ k, k < cl.length ∧
        RimEdgeComplete G cl (insert v Y) k ∧ RimEdgeComplete G cl (insert v Y) (k + 1) ∧
        ∀ p1, cyc cl k 0 = some p1 → ∀ u ∈ cl, G.Adj v u →
          cyc cl k 0 ≠ some u → cyc cl k 1 ≠ some u → cyc cl k 2 ≠ some u →
          SameWheelParity G cl Y u p1) ∨
    (∃ k, k < cl.length ∧ RimEdgeComplete G cl Y k ∧ RimEdgeComplete G cl Y (k + 1) ∧
      ∃ f : List V, f ≠ [] ∧ (∀ x ∈ f, x ∈ F) ∧
        ∃ p1 p3, cyc cl k 0 = some p1 ∧ cyc cl k 2 = some p3 ∧
          IsInducedPath G (p1 :: f ++ [p3]) ∧
          ∀ x ∈ f, ∀ t, 3 ≤ t → t < cl.length → ∀ u, cyc cl k t = some u → ¬ G.Adj x u) := by sorry

end SPGT.S16
