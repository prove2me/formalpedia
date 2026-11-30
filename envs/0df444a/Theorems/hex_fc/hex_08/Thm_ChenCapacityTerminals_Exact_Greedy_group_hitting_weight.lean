-- Prove2me | Theorems.hex_fc.hex_08.Thm_ChenCapacityTerminals_Exact_Greedy_group_hitting_weight
-- name    : ChenCapacityTerminals.Exact.Greedy.group_hitting_weight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:55:15.373568+00:00
-- url     : https://prove2.me/theorems/fc08d3f9-ebbf-558d-a280-f7a21f3d5140
-- title:
--   Lemma 2.2: hitting every full group of $d$ sorted tails captures $\ge (f(C)-d\tau)/d$
-- statement:
--   This is the weight bound in the proof of Lemma 2.2: $d\,w(D\setminus C,C)\ge f(C)-d\tau$.
--
--   Let $w_0\ge w_1\ge w_2\ge\dots\ge 0$ be the external tail weights of a source $C$, sorted in nonincreasing order, and let the list consist of the first $N$ of them. Split the list into consecutive groups of $d\ge 1$ tails: the full groups are $G_j=\{jd,\dots,(j+1)d-1\}$ for $j<\lfloor N/d\rfloor$, followed by a possibly shorter last group. Suppose every tail weighs at most $\tau$ (that is, $w_0\le\tau$), and that a hitting set picks one tail $x_j\in G_j$ from every full group. Then
--   $$\sum_{i<N}w_i-d\tau\ \le\ d\sum_{j<\lfloor N/d\rfloor}w_{x_j}.$$
--
--   In the paper, "a tail hitting a full group weighs at least the total mass of the following group divided by $d$, also when that following group is partial". Summing over consecutive groups gives $d\,w(D\setminus C,C)\ge f(C)-d\tau\ge L-d\tau=3L/4$. Here $f(C)=\sum_i w_i$ is the entering weight of $C$, and $\tau=L/(4d)$.
--
--   **Formalization Note.** The weights are an antitone, nonnegative function $w:\mathbb N\to\mathbb R$ restricted to indices below $N$. Only the upper bound $x_j<(j+1)d$ of the hitting choice is used.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, proof of Lemma 2.2: 'A tail hitting a full group weighs at least the total mass of the following group divided by d, also when that following group is partial ... d w(D\C, C) ≥ f(C) − dτ ≥ L − dτ = 3L/4'.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Greedy

open Finset in
theorem group_hitting_weight (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i) (N d : ℕ) (hd : 1 ≤ d)
    (τ : ℝ) (hτ : w 0 ≤ τ) (x : ℕ → ℕ)
    (hx : ∀ j < N / d, j * d ≤ x j ∧ x j < (j + 1) * d) :
    (range N).sum w - d * τ ≤ d * (range (N / d)).sum (fun j => w (x j)) := by sorry

end ChenCapacityTerminals.Exact.Greedy
