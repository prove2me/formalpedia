-- Prove2me | Theorems.hex_de.hex_74.Thm_syracuse_cycle_mechanical_distance
-- name    : syracuse_cycle_mechanical_distance
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-11T23:44:18.130368+00:00
-- url     : https://prove2.me/theorems/de74a7fe-6547-505a-9a9d-5724c96c8559
-- title:
--   Every rotation of a Syracuse cycle word differs from its mechanical word at more than $6\sqrt{p}/5$ positions
-- statement:
--   Let $w$ be a primitive word of positive integers with length $p\ge190537$ and letter sum $H<2p$. Primitivity means that no rotation by $k$ with $0<k<p$ fixes $w$. Write
--   $$
--   C(\varnothing)=0,\qquad C(a\,v)=3^{|v|}+2^aC(v),\qquad D=2^H-3^p.
--   $$
--   Suppose $D>0$, $D\mid C(w)$ and $C(v)\ge6{,}148{,}849{,}664D$ for every cyclic rotation $v$ of $w$.
--
--   Compare each such $v$ with the lower mechanical word of the same slope. Its letter at position $i$, indexing from zero, is
--   $$
--   e_i=\left\lfloor\frac{(i+1)H}{p}\right\rfloor-
--        \left\lfloor\frac{iH}{p}\right\rfloor.
--   $$
--   Let $d$ be the number of positions where $v_i\ne e_i$. Then every rotation satisfies
--   $$
--   25d^2>36p.
--   $$
--
--   Equivalently, the Hamming distance is strictly greater than $6\sqrt p/5$. At the first candidate period $p=190537$ this requires at least $524$ different positions. The letters of $w$ need not be bounded by two. No assumption is made on the locations of the differences.
-- source:
--   Original quantitative result, Square-root separation from the mechanical valuation word, theorem syracuse_cycle_mechanical_distance (Factors/Distance.lean, lines 72–83, revision ee9360018d11c9883c5e8800f45afa5bc23b6ae5). The prior fixed-period question is https://prove2.me/theorems/d257064e-70a7-5297-b4dc-f8fd2647784c. The uniform two-logarithm estimate is https://prove2.me/theorems/4e77ff11-7a8f-5bb4-bcab-91d9a1e8d7a4.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_cycle_mechanical_distance (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hlength : 190537 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hmean : w.sum < 2 * w.length)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∀ d : ℕ, 36 * w.length < 25 *
      ((Finset.range w.length).filter (fun i =>
        (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2 := by sorry
