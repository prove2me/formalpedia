-- Prove2me | Theorems.hex_e9.hex_b5.Thm_XYSort_shifted_prefix_scale
-- name    : XYSort.shifted_prefix_scale
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T21:02:29.17873+00:00
-- url     : https://prove2.me/theorems/e9b5b177-9133-5c25-986f-750df42a5310
-- title:
--   Sorting $X+Y$ with two shifted binary prefixes
-- statement:
--   Let $0\le a<b<2^d$ be integers. Write $D=d+3$, $s=\lfloor 2^D/3\rfloor$, and $h=\lfloor\log_2(b-a)\rfloor$. Both shifted integers fit in $D$ bits. Let $t$ be the larger of the longest common prefix lengths of the two pairs $(a,b)$ and $(a+s,b+s)$ in $D$ bits, including leading zeros. Then
--
--   $$D-t\in\{h+1,h+2,h+3\}.$$
--
--   Thus each scale yields at most three depths to test in the sampled prefix tree.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, p. 15, Section 6.1, equation (5). The two input sums are written in increasing order.

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Insert

theorem XYSort.shifted_prefix_scale {d a b : ℕ} (hab : a < b) (hb : b < 2^d) :
    let D := d+3
    let s := 2^D / 3
    let lcp := fun x y : ℕ => Nat.findGreatest (fun t => x / 2^(D-t) = y / 2^(D-t)) D
    let t := max (lcp a b) (lcp (a+s) (b+s))
    let h := Nat.log 2 (b-a)
    a+s < 2^D ∧ b+s < 2^D ∧ D-t ∈ ({h+1,h+2,h+3} : Finset ℕ) := by sorry
