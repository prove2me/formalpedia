-- Prove2me | Theorems.hex_dc.hex_79.Thm_syracuse_descent_27_mod96_1148307228_to_1349633883
-- name    : syracuse_descent_27_mod96_1148307228_to_1349633883
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-11-30T21:34:34.017157+00:00
-- url     : https://prove2.me/theorems/dc79519a-f048-5cf2-a23e-194d8909ca0e
-- title:
--   Syracuse descent into the verified basin for multiples of three congruent to 27 modulo 32
-- statement:
--   Let $T$ send an odd integer $x$ to the odd part of $3x+1$. Every multiple of $3$ with $x\equiv27\pmod{32}$ and $1{,}148{,}307{,}228\le x<1{,}349{,}633{,}883$ has an iterate $T^t(x)$, $t\le362$, that is smaller than both $x$ and $1{,}291{,}845{,}632$. There are exactly $2^{21}$ such starting values.
-- source:
--   Specialized computation for the 27 modulo 32 branch. Adaptation of the kernel-checked parity-prefix covering method attributed to immiq in https://prove2.me/submissions/3b078cdf-2b44-40a9-980c-0b0004153dfa . The new starting progressions, affine comparison functions and certified intervals are specified here.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate

theorem syracuse_descent_27_mod96_1148307228_to_1349633883 (x : ℕ) (hl : 1148307228 ≤ x) (hu : x < 1349633883)
    (hclass : x % 32 = 27) (hthree : 3 ∣ x) :
    ∃ t : ℕ, t ≤ 362 ∧ syracuseStep^[t] x < x ∧ syracuseStep^[t] x < 1291845632 := by sorry
