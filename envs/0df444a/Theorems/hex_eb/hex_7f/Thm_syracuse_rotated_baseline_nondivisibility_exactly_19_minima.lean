-- Prove2me | Theorems.hex_eb.hex_7f.Thm_syracuse_rotated_baseline_nondivisibility_exactly_19_minima
-- name    : syracuse_rotated_baseline_nondivisibility_exactly_19_minima
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:07:50.303548+00:00
-- url     : https://prove2.me/theorems/eb7f752b-195d-5cd7-97b6-ef278389f7b1
-- title:
--   Rotated-baseline nondivisibility for words with exactly 19 entries $\ge 2$
-- statement:
--   Keep every hypothesis of the [rotated-baseline leaf](https://prove2.me/theorems/9f28e7b8-804f-4efd-83e3-1e68362b2b34) on a word $w$ of positive Syracuse valuations, of length $p=|w|\ge 6291$ and sum $H=\sum w$, with $3^p<2^H$: primitivity, the two mean bounds, the baseline budget, and the rotated baseline $2310000\,(2^H-3^p)\le c(w^{(d)})$ for every rotation $w^{(d)}$, where $c$ is the Syracuse affine constant. Assume in addition that exactly $19$ entries of $w$ are at least $2$. Prove that $2^H-3^p$ does not divide $c(w)$.
--
--   In cycle language: there is no odd Syracuse cycle above the baseline whose classical shortcut map has exactly 19 local minima. It extends the [case of at most 18](https://prove2.me/theorems/f9358e63-ab41-5147-945b-d4126ae18539) by one.
-- source:
--   Child of Prove2me theorem 894333d1-829c-57d2-9932-d9f71c848692 (Collatz Conjecture mission). Background on m-cycles: J. Simons and B. de Weger, Theoretical and computational bounds for m-cycles of the 3n+1 problem, Acta Arith. 117 (2005), 51-70.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_rotated_baseline_nondivisibility_exactly_19_minima (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hNineteen : (w.filter (fun a => 2 ≤ a)).length = 19) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
