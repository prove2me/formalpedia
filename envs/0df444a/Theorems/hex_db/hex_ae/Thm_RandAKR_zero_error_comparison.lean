-- Prove2me | Theorems.hex_db.hex_ae.Thm_RandAKR_zero_error_comparison
-- name    : RandAKR.zero_error_comparison
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:25:58.372882+00:00
-- url     : https://prove2.me/theorems/dbae64aa-0bd5-5d85-9344-4308d2b91632
-- title:
--   Remark (zero-error complexity) — $R_{1/3}(h)\le 3R_0(h)+1$
-- statement:
--   Let $h:2^\Omega\to\{0,1\}$ be a Boolean function on a finite set $\Omega$ of coordinates. Let $R_{1/3}(h)$ be its bounded-error randomized query complexity, and let $R_0(h)$ be the least worst-case expected number of queries of a randomized algorithm that is always correct. Then
--   $$R_{1/3}(h)\ \le\ 3R_0(h)+1.$$
--
--   This transfers lower bounds for bounded-error algorithms to zero-error algorithms.
--
--   **Formalization Note** The inequality is stated in the extended nonnegative reals, where $R_0$ takes its values. The paper writes it for a graph property $f$; its argument applies to any Boolean function on finitely many coordinates.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 2, Remark (Zero-error complexity), last sentence

import Mathlib
import Definitions.hex_67.hex_22.Def_RandAKR_Query

namespace RandAKR
theorem zero_error_comparison {Ω : Type} [Finite Ω] (h : Set Ω → Bool) :
    (R h : ENNReal) ≤ 3 * R0 h + 1 := by sorry
end RandAKR
