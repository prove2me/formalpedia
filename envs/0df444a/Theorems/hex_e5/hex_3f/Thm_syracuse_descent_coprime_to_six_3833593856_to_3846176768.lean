-- Prove2me | Theorems.hex_e5.hex_3f.Thm_syracuse_descent_coprime_to_six_3833593856_to_3846176768
-- name    : syracuse_descent_coprime_to_six_3833593856_to_3846176768
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T14:42:14.851476+00:00
-- url     : https://prove2.me/theorems/e53f81bf-2990-597b-8ee5-f76a9877113d
-- title:
--   Syracuse descent for starts coprime to 6 in $[3{,}833{,}593{,}856,\ 3{,}846{,}176{,}768)$
-- statement:
--   Let $T(n)$ be the Syracuse map, which sends $n$ to the odd part of $3n+1$. Let $x$ be an integer with
--
--   $$3{,}833{,}593{,}856\le x<3{,}846{,}176{,}768$$
--
--   that is divisible by neither $2$ nor $3$. Then some iterate of $T$ is strictly smaller than the starting value:
--
--   $$\exists\, t\in\mathbb N,\qquad T^{t}(x)<x.$$
--
--   The band has width $12\cdot 2^{20}=12{,}582{,}912$ and is band 207 of 390 in a partition of $[1{,}241{,}513{,}984,\ 6{,}148{,}849{,}664)$, continuing the 97 bands of the same width between $20{,}971{,}520$ and $1{,}241{,}513{,}984$. Multiples of $3$ are left out on purpose: a value $T(y)$ is never divisible by $3$, so no multiple of $3$ lies on a cycle of $T$, and the statement is exactly what is needed to show that the least element of a Syracuse cycle cannot lie in this band. This is a finite statement, an instance of the computational verification of the Collatz conjecture for all starting values below $2^{68}$.
-- source:
--   D. Barina, Convergence verification of the Collatz problem, The Journal of Supercomputing 77 (2021), 2681-2688, https://doi.org/10.1007/s11227-020-03368-x, Section 1 (all starting values below 2^68 converge to 1); this theorem is the finite instance for the stated band, in the stopping-time form of R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976), 241-252.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_descent_coprime_to_six_3833593856_to_3846176768 (x : ℕ) (hl : 3833593856 ≤ x) (hu : x < 3846176768)
    (hodd : ¬2 ∣ x) (hthree : ¬3 ∣ x) : ∃ t : ℕ, syracuseStep^[t] x < x := by sorry
