-- Prove2me | Theorems.hex_f8.hex_c7.Thm_syracuse_nontrivial_period_coordinates_at_6148849664
-- name    : syracuse_nontrivial_period_coordinates_at_6148849664
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T15:50:28.92348+00:00
-- url     : https://prove2.me/theorems/f8c71fe0-345c-5c60-81f0-c55cd5bee713
-- title:
--   Every nontrivial Syracuse cycle has period at least $190{,}537$
-- statement:
--   Let $T(n)$ be the Syracuse map, the odd part of $3n+1$, and let $v_2$ denote the exponent of $2$. Suppose $m>0$, $p>0$, $T^{p}(m)=m$ and $m\neq 1$, and put
--
--   $$K=\sum_{i=0}^{p-1} v_2\bigl(3T^{i}(m)+1\bigr).$$
--
--   Then there are positive integers $a,b$ with
--
--   $$p = 111202\,a + 79335\,b,\qquad K = 176251\,a + 125743\,b,$$
--
--   and in particular $p\ge 190{,}537$.
--
--   The two generators satisfy $176251/111202 < \log_2 3 < 125743/79335$ and $125743\cdot 111202 - 176251\cdot 79335 = 1$, so they are Farey neighbours; both are convergents of $\log_2 3$, and their mediant $301994/190537$ is the next convergent. The statement is the analogue, at the cycle baseline $6{,}148{,}849{,}664$ ([no nontrivial cycle meets $[1,\ 6{,}148{,}849{,}664)$](https://prove2.me/theorems/511220de-17ea-5da1-818e-6173d949ebd8)), of [the coordinate theorem at $1{,}241{,}513{,}984$](https://prove2.me/theorems/a093b898-08bc-5e1e-8112-2e286d7af04d), whose generators were $(31867,50508)$ and $(47468,75235)$, and of Eliahou's description of admissible cycle lengths. It implies that theorem's conclusion: $a\,(111202,176251)+b\,(79335,125743)=(2a+b)\,(31867,50508)+(a+b)\,(47468,75235)$. No minimality of the return time $p$ is assumed.
-- source:
--   S. Eliahou, The 3x+1 problem: new lower bounds on nontrivial cycle lengths, Discrete Mathematics 118 (1993), 45-56, https://doi.org/10.1016/0012-365X(93)90052-U, Theorem 1.1 and Section 2 (the bound log2(3) < K/p <= log2(3 + 1/min) and the Farey-pair decomposition of (p, K)); here instantiated with the cycle minimum bound 6,148,849,664 in place of 2^40.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem syracuse_nontrivial_period_coordinates_at_6148849664 (m p : ℕ) (hm : 0 < m) (hp : 0 < p)
    (hcycle : syracuseStep^[p] m = m) (hne : m ≠ 1) :
    let K := ∑ i ∈ Finset.range p, (3*syracuseStep^[i] m+1).factorization 2
    190537 ≤ p ∧ (∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      p = 111202*a + 79335*b ∧ K = 176251*a + 125743*b) := by sorry
