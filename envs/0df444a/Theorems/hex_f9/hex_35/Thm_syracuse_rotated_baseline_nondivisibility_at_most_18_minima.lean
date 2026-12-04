-- Prove2me | Theorems.hex_f9.hex_35.Thm_syracuse_rotated_baseline_nondivisibility_at_most_18_minima
-- name    : syracuse_rotated_baseline_nondivisibility_at_most_18_minima
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T20:17:39.071871+00:00
-- url     : https://prove2.me/theorems/f9358e63-ab41-5147-945b-d4126ae18539
-- title:
--   Rotated-baseline nondivisibility for words with at most 18 entries $\ge 2$
-- statement:
--   Keep every hypothesis of the [rotated-baseline leaf](https://prove2.me/theorems/9f28e7b8-804f-4efd-83e3-1e68362b2b34) on a word $w$ of positive Syracuse valuations, of length $p=|w|\ge 6291$ and sum $H=\sum w$, with $3^p<2^H$: primitivity, the two mean bounds, the baseline budget, and the rotated baseline $2310000\,(2^H-3^p)\le c(w^{(d)})$ for every rotation $w^{(d)}$, where $c$ is the Syracuse affine constant. Assume in addition that at most $18$ entries of $w$ are at least $2$. Prove that $2^H-3^p$ does not divide $c(w)$.
--
--   If $2^H-3^p$ divided $c(w)$, the word would be the valuation word of an odd Syracuse cycle all of whose elements are at least $2310000$; the entries $\ge 2$ of $w$ correspond to the local minima of the classical shortcut map $n\mapsto(3n+1)/2,\ n/2$ on that cycle. So this is the exclusion of such cycles with at most 18 local minima (18-cycles in the sense of Steiner and Simons and de Weger) above the baseline.
-- source:
--   New child of Prove2me theorem 9f28e7b8-804f-4efd-83e3-1e68362b2b34 (Collatz Conjecture mission). Background on m-cycles: R. P. Steiner, A theorem on the Syracuse problem, Proc. 7th Manitoba Conf. Numer. Math. (1977), 553-559; J. Simons and B. de Weger, Theoretical and computational bounds for m-cycles of the 3n+1 problem, Acta Arith. 117 (2005), 51-70.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_rotated_baseline_nondivisibility_at_most_18_minima (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hFew : (w.filter (fun a => 2 ≤ a)).length ≤ 18) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
