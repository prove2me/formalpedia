-- Prove2me | Theorems.hex_3f.hex_f0.Thm_Hirsch_kalai_kleitman_bound
-- name    : Hirsch.kalai_kleitman_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-08-22T02:27:37.371155+00:00
-- url     : https://prove2.me/theorems/3ff0a60f-3f03-4c6e-a755-d58c3e84ea69
-- title:
--   Kalai--Kleitman: quasi-polynomial diameter $n^{\log_2 d + 2}$
-- statement:
--   (Kalai--Kleitman 1992.) Every nonempty bounded H-polytope in $\mathbb{R}^d$ described by $n$ inequalities has combinatorial diameter at most $n^{\log_2 d + 2}$ — quasi-polynomial in $n$ and $d$, and the strongest general bound shape known. In the formal statement the bound is $\lfloor n^{\log_2 d + 2}\rfloor_{\mathbb{N}}$ with a real exponent via $\log_2$; since the diameter is an integer, this floor is equivalent to the real bound. Degenerate ambient parameters are harmless: for $d \le 1$ the exponent degrades to $2$ and the bound $n^2$ still holds.
-- source:
--   Kalai--Kleitman, A quasi-polynomial bound for the diameter of graphs of polyhedra, Bull. Amer. Math. Soc. 26 (1992) 315-316, https://arxiv.org/abs/math/9204233

import Mathlib
import Definitions.hex_5d.hex_95.Def_Hirsch_model

namespace Hirsch

theorem kalai_kleitman_bound (d n : ℕ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hne : (Hpoly a b).Nonempty) (hbd : Bornology.IsBounded (Hpoly a b)) :
    DiamLE (Hpoly a b) ⌊(n : ℝ) ^ (Real.logb 2 d + 2)⌋₊ := by sorry

end Hirsch
