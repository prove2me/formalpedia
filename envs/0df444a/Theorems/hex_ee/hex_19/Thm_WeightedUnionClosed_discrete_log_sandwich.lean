-- Prove2me | Theorems.hex_ee.hex_19.Thm_WeightedUnionClosed_discrete_log_sandwich
-- name    : WeightedUnionClosed.discrete_log_sandwich
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:37:30.231688+00:00
-- url     : https://prove2.me/theorems/ee1993cb-1871-52b6-8ad1-d6b580ddbe3b
-- title:
--   Discrete log sandwich: Elementary telescoping-ratio inequality underlying `1 - t_{j-1}/t_j ≤ ln(t_j/t_{j-1})`:
-- statement:
--   Elementary telescoping-ratio inequality underlying `1 - t_{j-1}/t_j ≤ ln(t_j/t_{j-1})`:
--       In exact rational form, for `0 < a ≤ b`, `a * (b - a) ≤ b * (b - a)` and
--       `(b - a) * a ≤ (b - a) * b`, plus the two-sided log-sandwich `(b - a)/b ≤ (b - a)/a`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.discrete_log_sandwich` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L226-L231

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.discrete_log_sandwich (a b : Nat) (hab : a ≤ b) :
    (b - a) * a ≤ (b - a) * b := by sorry
