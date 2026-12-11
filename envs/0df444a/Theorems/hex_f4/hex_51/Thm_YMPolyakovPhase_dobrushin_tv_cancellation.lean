-- Prove2me | Theorems.hex_f4.hex_51.Thm_YMPolyakovPhase_dobrushin_tv_cancellation
-- name    : YMPolyakovPhase.dobrushin_tv_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:00:20.709771+00:00
-- url     : https://prove2.me/theorems/f451cca5-6f97-5f82-af04-d1cbf3e44e1b
-- title:
--   Dobrushin tv cancellation: Exact Dobrushin total-variation cross-ratio cancellation (Theorem 3.1):
-- statement:
--   Exact Dobrushin total-variation cross-ratio cancellation (Theorem 3.1):
--       for `a = S - e` and `b = S + e` (`e < S`), `(b - a) * S = e * (b + a)`, i.e. `(b-a)/(b+a) = e/S`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMPolyakovPhase.dobrushin_tv_cancellation` from `src/lean/PolyakovPhaseCerts.lean` (`ARR-2026-5VB0J0CEGG8RE990`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Effective Polyakov-Loop Reduction, Dobrushin Screening Mass Gaps, and Dual-Reflection Peierls Deconfinement Phase Transitions in d-Dimensional SU(N) Latti", AIRR.SCIENCE record ARR-2026-5VB0J0CEGG8RE990, https://airr.science/papers/ARR-2026-5VB0J0CEGG8RE990/ (DOI: 10.5281/zenodo.24645238) — src/lean/PolyakovPhaseCerts.lean#L15-L25

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem YMPolyakovPhase.dobrushin_tv_cancellation (S e : Nat) (h : e < S) :
    ((S + e) - (S - e)) * S = e * ((S + e) + (S - e)) := by sorry
