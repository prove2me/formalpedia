-- Prove2me | Theorems.hex_f4.hex_4f.Thm_CitySIS_sis_le_cr
-- name    : CitySIS.sis_le_cr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:41.437236+00:00
-- url     : https://prove2.me/theorems/f44f57f4-df8c-50c8-9c34-5624dc8c2e0a
-- title:
--   An $\mathrm{SIS}_1$ solver gives a collision finder for Ajtai's function
-- statement:
--   Setting: $q \ge 1$ is any modulus, $A$ is uniform in $\mathbb{Z}_q^{n \times \iota}$ with $m = |\iota|$, $f_A(x) = Ax \bmod q$ on $x \in \{0,1\}^\iota$, and adversaries are arbitrary functions of their inputs and of a uniform coin from a finite set. For every $\mathrm{SIS}_1$ solver $B$, let $\mathsf{sisRed}(B)$ run $B$ on $A$ to get $z \in \mathbb{Z}^\iota$ and output the pair $(x, x')$ with $x_j = [z_j = 1]$ and $x'_j = [z_j = -1]$. Then $$\mathsf{Adv}^{\mathrm{sis}}_1(B) \le \mathsf{Adv}^{\mathrm{cr}}(\mathsf{sisRed}(B)).$$
-- source:
--   M. Ajtai, Generating hard instances of lattice problems, STOC 1996, https://doi.org/10.1145/237814.237838; O. Goldreich, S. Goldwasser, S. Halevi, Collision-free hashing from lattice problems, 1996, https://eprint.iacr.org/1996/009 (converse direction, folklore) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySIS

/-- **SIS with `‖z‖∞ ≤ 1` from collisions of Ajtai's function** (converse of `cr_eq_sis`). For
every `SIS_1` solver `B`, the fixed collision finder `sisRed B`, which outputs the positive and
the negative part of `z`, succeeds whenever `B` does. -/
theorem sis_le_cr {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : SISAdv q n ι) :
    advSIS 1 B ≤ advCR (sisRed B) := by
  sorry

end CitySIS
