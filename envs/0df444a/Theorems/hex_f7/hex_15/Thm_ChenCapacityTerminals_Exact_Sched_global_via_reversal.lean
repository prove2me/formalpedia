-- Prove2me | Theorems.hex_f7.hex_15.Thm_ChenCapacityTerminals_Exact_Sched_global_via_reversal
-- name    : ChenCapacityTerminals.Exact.Sched.global_via_reversal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:10:51.591173+00:00
-- url     : https://prove2.me/theorems/f715eace-92fb-4533-bfab-db4cc24a8f8a
-- title:
--   Theorem 1.1: global directed min cut from rooted cuts in $G$ and $G^{\mathrm{rev}}$
-- statement:
--   This is the global-cut step at the end of the proof of Theorem 1.1: a global directed minimum cut follows from two rooted computations, one on $G$ and one on its reversal $G^{\mathrm{rev}}$, with the same arbitrary root $r$.
--
--   Let $G$ have arcs $e$ from $\mathrm{tl}(e)$ to $\mathrm{hd}(e)$ with capacities $c(e)$. Let $f_G(S)$ be the capacity entering a sink side $S\subseteq V$ in $G$, and $f_{G^{\mathrm{rev}}}(T)$ the capacity entering $T$ in the reversal, where every arc runs from $\mathrm{hd}(e)$ to $\mathrm{tl}(e)$. Suppose $A\le f_G(S)$ for every $S$ avoiding $r$, and $B\le f_{G^{\mathrm{rev}}}(T)$ for every $T$ avoiding $r$. Then:
--
--   1. $f_{G^{\mathrm{rev}}}(V\setminus S)=f_G(S)$ for every $S$;
--   2. every $S$ excludes $r$, or its complement does;
--   3. $\min\{A,B\}\le f_G(S)$ for every $S\subseteq V$.
--
--   So when $A$ and $B$ are the two rooted optima, both attained, the cheaper candidate is a global minimum cut. A candidate from the reversal is converted back by complementation.
--
--   In the paper: "For a global cut, run the rooted algorithm on $G$ and $G^{\mathrm{rev}}$ with the same arbitrary root. Every directed cut either has its sink side excluding $r$ in the original graph or has its complementary sink side excluding $r$ in the reversal. Reversing the second result back and taking the cheaper candidate gives a global minimum cut."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, end of the proof of Theorem 1.1: 'For a global cut, run the rooted algorithm on G and Grev with the same arbitrary root. Every directed cut either has its sink side excluding r in the original graph or has its complementary sink side excluding r in the reversal.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

open Finset in
theorem global_via_reversal {V E : Type} [Fintype V] [DecidableEq V] (arcs : Finset E) (tl hd : E → V)
    (c : E → ℝ) (r : V) (A B : ℝ)
    -- A is a lower bound for rooted sink sides of G (sides avoiding r) ...
    (hA : ∀ S : Finset V, r ∉ S →
      A ≤ arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0)
    -- ... and B for rooted sink sides of the reversal G^rev (arc e runs hd e → tl e)
    (hB : ∀ T : Finset V, r ∉ T →
      B ≤ arcs.sum fun e => if hd e ∉ T ∧ tl e ∈ T then c e else 0) :
    -- a sink side of G has the same value as its complement in the reversal
    (∀ S : Finset V,
      (arcs.sum fun e => if hd e ∉ Sᶜ ∧ tl e ∈ Sᶜ then c e else 0) =
        arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) ∧
    -- every sink side of G excludes r, or its complement does
    (∀ S : Finset V, r ∉ S ∨ r ∉ Sᶜ) ∧
    -- hence min(A, B) lower-bounds every directed cut of G
    (∀ S : Finset V,
      min A B ≤ arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) := by sorry

end ChenCapacityTerminals.Exact.Sched
