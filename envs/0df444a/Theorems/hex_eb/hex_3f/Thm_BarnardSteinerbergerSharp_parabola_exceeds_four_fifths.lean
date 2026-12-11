-- Prove2me | Theorems.hex_eb.hex_3f.Thm_BarnardSteinerbergerSharp_parabola_exceeds_four_fifths
-- name    : BarnardSteinerbergerSharp.parabola_exceeds_four_fifths
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:43:59.747332+00:00
-- url     : https://prove2.me/theorems/eb3f5149-0d0a-547d-b38a-d7254faf4bf1
-- title:
--   Parabola exceeds four fifths: Bootstrap lower bound: J(g_cap)^2 = 6627/10240 > 16/25 = (4/5)^2
-- statement:
--   Bootstrap lower bound: J(g_cap)^2 = 6627/10240 > 16/25 = (4/5)^2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.parabola_exceeds_four_fifths` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L85-L86

theorem BarnardSteinerbergerSharp.parabola_exceeds_four_fifths :
    (16 : Int) * 10240 < 6627 * 25 := by sorry
