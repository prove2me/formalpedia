-- Prove2me | Theorems.hex_fe.hex_55.Thm_MounirSy_MainOddFusionRoots
-- name    : MounirSy.MainOddFusionRoots
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:00.591488+00:00
-- url     : https://prove2.me/theorems/fe558359-3c47-521f-b173-77e5b1970db2
-- title:
--   All zeros of Kimberling’s odd-number row polynomials lie on the unit circle
-- statement:
--   Let $b_{ij}=\sum_{t=0}^{\min(i,j)}(2(i-t)+1)(2(j-t)+1)$. The row polynomial is $P_n(X)=\sum_{k=0}^n b_{k,n-k}X^k$.
--
--   For the antidiagonal polynomial $P_n$ of the odd-number self-fusion matrix, every natural number $n$ and every complex number $z$ satisfy
--   $$P_n(z)=0\quad\Longrightarrow\quad |z|=1.$$
--   This is Peter Bala’s conjecture for OEIS A202674.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/007-odd-fusion/OddFusion.lean#L280-L285

import Definitions.hex_3e.hex_b2.Def_MounirSy_OddFusionRoots

open OddFusion

theorem MounirSy.MainOddFusionRoots (n : ℕ) (x : ℂ) (h : (rowPolynomial n).IsRoot x) :
    ‖x‖ = 1 := by sorry
