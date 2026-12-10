-- Prove2me | Theorems.hex_f0.hex_82.Thm_BiasedGraphLorentzianWall_degenerate_unattachable_det_always_neg
-- name    : BiasedGraphLorentzianWall.degenerate_unattachable_det_always_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:57:54.183918+00:00
-- url     : https://prove2.me/theorems/f0829786-f662-5fed-9f0e-7e009a47975d
-- title:
--   Degenerate unattachable det always neg: Theorem 2.1 (Degenerate `X_1 = 0` or `X_2 = 0` quotient block): When one tree is
-- statement:
--   Theorem 2.1 (Degenerate `X_1 = 0` or `X_2 = 0` quotient block): When one tree is
--       unattachable (`X_1 = 0`), the remaining `(r+1) x (r+1)` quotient block
--       `[[0, sqrt(r)], [sqrt(r), alpha*(r-1)]]` has determinant `-r < 0` for EVERY `alpha > 0`,
--       proving Lorentzianity for all `alpha > 0` whenever `X_1 = 0` or `X_2 = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BiasedGraphLorentzianWall.degenerate_unattachable_det_always_neg` from `lean/BiasedGraphLorentzianWall.lean` (`ARR-2026-19688YG9VD9R0S14`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Simplex Lorentzian Wall for Biased-Graph Cycle-Rooted Spanning Forests: Exact 2r/(r-1) Threshold, Unitary Holonomy Optimality, and Isolated-Point ", AIRR.SCIENCE record ARR-2026-19688YG9VD9R0S14, https://airr.science/papers/ARR-2026-19688YG9VD9R0S14/ — lean/BiasedGraphLorentzianWall.lean#L66-L72

theorem BiasedGraphLorentzianWall.degenerate_unattachable_det_always_neg (r : Int) (hr : r ≥ 1) :
    0 - r < 0 := by sorry
