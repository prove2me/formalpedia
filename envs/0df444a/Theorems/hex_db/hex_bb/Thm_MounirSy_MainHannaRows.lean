-- Prove2me | Theorems.hex_db.hex_bb.Thm_MounirSy_MainHannaRows
-- name    : MounirSy.MainHannaRows
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:29:40.177776+00:00
-- url     : https://prove2.me/theorems/dbbb0297-a35d-56af-a5c9-221323f014d5
-- title:
--   A uniform order-five recurrence for Hanna’s rows and the quadratic row-two recurrence
-- statement:
--   The entries are $a_{r,n}=\sum_{k=0}^n\binom{2k+r}k\binom{2k+r}{n-k}$. The coefficient functions define two six-term operators and a differential operator on the row-two series.
--
--   For every $r\ge0$ and $n\ge5$, the six successive entries ending at $a_{r,n}$ satisfy the order-five recurrence defined by $d_0,\ldots,d_5$, evaluated at $h=2n+r$ and $z=n(n+r)$. Row two also satisfies the recurrence defined by $c_0,\ldots,c_5$ with quadratic coefficients. If $D$ is the specified differential operator, $F$ the row-two series and $\theta=x\,d/dx$, then
--   $$(\theta^2-\theta)D(F)=0.$$
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/006-hanna-rows/HannaRows.lean#L383-L392

import Definitions.hex_a2.hex_3b.Def_MounirSy_HannaRows

open HannaRows

theorem MounirSy.MainHannaRows :
    (∀ r n : ℕ, 5 ≤ n →
      let h : ℚ := 2*(n:ℚ)+r
      let z : ℚ := (n:ℚ)*(n+r)
      combine r n (d0 h z) (d1 h z) (d2 h z) (d3 h) (d4 h) (d5 h) = 0) ∧
    (∀ n : ℕ, 5 ≤ n →
      combine 2 n (c0 n) (c1 n) (c2 n) (c3 n) (c4 n) (c5 n) = 0) ∧
    (theta (theta (differential series)) - theta (differential series) = 0) := by sorry
