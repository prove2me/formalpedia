-- Prove2me | Theorems.hex_f5.hex_7c.Thm_BispelsEtAl2026_corollary_3_7
-- name    : BispelsEtAl2026.corollary_3_7
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:39:26.791155+00:00
-- url     : https://prove2.me/theorems/f57ca8b0-6027-5607-a082-476166dca29a
-- title:
--   Infinitely many $b$-repdigit Sierpiński numbers for $b>78557$
-- statement:
--   For every integer $b>78557$, the set of numbers $N$ that are $b$-repdigits (that is, $N=d_b^{(t)}$ with $0<d<b$ and $t\ge1$) and Sierpiński numbers is infinite.
--
--   Here the $b$-repinteger $k_b^{(t)}=k\,(b^{\ell t}-1)/(b^\ell-1)$ with $\ell=\lfloor\log_b k\rfloor+1$ is $k$ written $t$ times in base $b$; a Sierpiński (Riesel) number is an odd $k$ with $k\cdot2^n+1$ ($k\cdot2^n-1$) composite for every positive $n$.
-- source:
--   C. Bispels, M. Cohen, J. Harrington, J. Lowrance, K. Pontes, L. Schaumann, T. W. H. Wong, On Sierpinski and Riesel Repdigits and Repintegers, INTEGERS 26 (2026) A12, arXiv:2505.00778v2, https://arxiv.org/abs/2505.00778 p. 6, Corollary 3.7.

import Definitions.hex_ee.hex_d6.Def_BispelsEtAl2026_Defs
import Mathlib.Data.Set.Finite.Basic

open BispelsEtAl2026

namespace BispelsEtAl2026
theorem corollary_3_7 (b : ℕ) (hb : 78557 < b) :
    {N : ℕ | ∃ d t : ℕ, 0 < d ∧ d < b ∧ 0 < t ∧ N = repinteger b d t ∧ IsSierpinski N}.Infinite := by
  sorry
end BispelsEtAl2026
