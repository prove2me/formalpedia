-- Prove2me | Theorems.hex_df.hex_af.Thm_CS494S_Cmp_cmpOut_eq
-- name    : CS494S.Cmp.cmpOut_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:27:00.357872+00:00
-- url     : https://prove2.me/theorems/dfaf283d-e73f-5b32-ad3c-c022cb330710
-- title:
--   Constant-depth symmetric comparator computes $[y<x]$
-- statement:
--   Let $F,Q\ge 1$ and let $x,y$ be natural numbers with $x,y<2^{Q^2F}$, viewed as $Q^2$ words of $F$ bits grouped into $Q$ super-blocks of $Q$ words. Let $\mathrm{cmpOut}_{F,Q}(x,y)$ be the output of the constant-depth symmetric-gate comparator defined in `CS494S_Cmp` (find the top super-block containing a differing bit, select it by XOR, find the top differing word in it, select it, find the top differing lane, and output the bit of $x$ there). Then
--
--   $$\mathrm{cmpOut}_{F,Q}(x,y)=[\,y<x\,].$$
--
--   This is the constant-depth comparison of two $b$-bit values used inside the SYM circuit for sorting (Corollary 3.3): every stage is an OR, XOR or "no higher index" NOR gate, so the comparator has constant depth, and with $F=Q$ it has $O(b)$ wires per gate level plus $O(Q^2)$ selection wires.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3, proof of Corollary 3.3 (constant-depth comparison [CSV84] and selection of the output value from the ordering)

import Definitions.hex_a4.hex_29.Def_CS494S_Cmp
import Mathlib.Data.List.Sort

namespace CS494S.Cmp
theorem cmpOut_eq (F Q x y : ℕ) (hF : 0 < F) (hQ : 0 < Q) (hx : x < 2 ^ (Q * Q * F))
    (hy : y < 2 ^ (Q * Q * F)) : cmpOut F Q x y = decide (y < x) := by sorry
end CS494S.Cmp
