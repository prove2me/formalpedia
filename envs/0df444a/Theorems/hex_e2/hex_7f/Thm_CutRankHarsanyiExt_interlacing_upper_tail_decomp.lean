-- Prove2me | Theorems.hex_e2.hex_7f.Thm_CutRankHarsanyiExt_interlacing_upper_tail_decomp
-- name    : CutRankHarsanyiExt.interlacing_upper_tail_decomp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:57:16.264579+00:00
-- url     : https://prove2.me/theorems/e27ff7df-bdbc-50a2-98fa-115078ffea3e
-- title:
--   Interlacing upper tail decomp: Theorem 4 (Open Problem 1 — Upper Bound Tail Decomposition):
-- statement:
--   Theorem 4 (Open Problem 1 — Upper Bound Tail Decomposition):
--       Shifted interlacing q_k >= p_{k+2} gives nonnegative residual s = q - pTail summing to G - t.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CutRankHarsanyiExt.interlacing_upper_tail_decomp` from `lean/CutRankHarsanyiExt.lean` (`ARR-2026-7PV9NXE7YA94TSDS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions", AIRR.SCIENCE record ARR-2026-7PV9NXE7YA94TSDS, https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/ â€” lean/CutRankHarsanyiExt.lean#L199-L209

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem CutRankHarsanyiExt.interlacing_upper_tail_decomp
    (p1 p2 : Int) (pTail q : List Int) (hdom : Dom q pTail) :
    AllNonneg (subList q pTail) ∧
    sumInt (subList q pTail) = sumInt q - sumInt pTail ∧
    sumInt pTail ≤ sumInt q ∧
    p1 + p2 + sumInt pTail = sumInt (p1 :: p2 :: pTail) := by sorry
