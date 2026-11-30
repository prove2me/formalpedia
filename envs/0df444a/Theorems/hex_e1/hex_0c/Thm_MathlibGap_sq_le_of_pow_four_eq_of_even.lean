-- Prove2me | Theorems.hex_e1.hex_0c.Thm_MathlibGap_sq_le_of_pow_four_eq_of_even
-- name    : MathlibGap.sq_le_of_pow_four_eq_of_even
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-29T23:46:41.890836+00:00
-- url     : https://prove2.me/theorems/e10c5ebf-3d88-5602-b990-92f7dcc02da1
-- title:
--   Even solutions of $x^4 - Dy^2 = 1$ come from the fundamental Pell solution
-- statement:
--   Let $D$ be a natural number that is not a perfect square, and let $x, y$ be natural numbers with $x$ even, $y \ge 1$ and
--
--   $$x^4 - D y^2 = 1.$$
--
--   Then $x^2$ is the first coordinate of the fundamental solution of the Pell equation $r^2 - D s^2 = 1$. Equivalently, every solution of that Pell equation in natural numbers with $s \ge 1$ satisfies
--
--   $$x^2 \le r.$$
--
--   In particular, for each $D$ the quartic equation has at most one solution in positive integers with $x$ even. This is the case of even $x$ of a theorem that goes back to Ljunggren (1942) and that Cohn (1997) states as follows: if the fundamental solution of $v^2 - D u^2 = 1$ is $a + b\sqrt{D}$, then the only possible solutions of $x^4 - D y^2 = 1$ are given by $x^2 = a$ and $x^2 = 2a^2 - 1$. The second value is odd, so it cannot occur for even $x$.
-- source:
--   J. H. E. Cohn, The Diophantine equation x^4 - Dy^2 = 1, II, Acta Arithmetica 78 (1997), 401-403, Theorem on p. 401 (restricted to even x), http://matwbn.icm.edu.pl/ksiazki/aa/aa78/aa7847.pdf; W. Ljunggren, Uber die Gleichung x^4 - Dy^2 = 1, Arch. Math. Naturv. 45 (5) (1942), 61-70

import Mathlib

theorem MathlibGap.sq_le_of_pow_four_eq_of_even (D x y : ℕ) (hD : ¬ IsSquare D) (hx : Even x) (hy : 0 < y)
    (h : x ^ 4 = D * y ^ 2 + 1) (r s : ℕ) (hs : 0 < s) (hrs : r ^ 2 = D * s ^ 2 + 1) :
    x ^ 2 ≤ r := by sorry
