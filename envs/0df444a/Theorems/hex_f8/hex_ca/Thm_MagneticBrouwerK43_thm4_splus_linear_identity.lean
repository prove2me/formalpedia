-- Prove2me | Theorems.hex_f8.hex_ca.Thm_MagneticBrouwerK43_thm4_splus_linear_identity
-- name    : MagneticBrouwerK43.thm4_splus_linear_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:18:14.344418+00:00
-- url     : https://prove2.me/theorems/f8ca3673-370c-5d01-a5a5-8f012fd76281
-- title:
--   Thm4 splus linear identity: Theorem 4 (Exact `S_+` Clique Linear-Part Identity)
-- statement:
--   Theorem 4 (Exact `S_+` Clique Linear-Part Identity).
--     For `W = sum_{u in S_+} w_u`, `s = |S_+|`, `x = s - W`, and `s <= 2*W`:
--     `2 * (s - 1) * W - s * (s - 1) = W^2 - x^2 - (W - x) <= W^2 - x^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticBrouwerK43.thm4_splus_linear_identity` from `src/lean/MagneticBrouwerK43Core.lean` (`ARR-2026-7QWGVECCR7953SDG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Breakdown of Brouwer's Laplacian Conjecture over Signed, Complex Magnetic, and Quaternionic Graphs: The Exact (3/2^(7/3)) k^(4/3) Asymptotic Law and Fixed", AIRR.SCIENCE record ARR-2026-7QWGVECCR7953SDG, https://airr.science/papers/ARR-2026-7QWGVECCR7953SDG/ (DOI: 10.5281/zenodo.24731535) â€” src/lean/MagneticBrouwerK43Core.lean#L243-L261

theorem MagneticBrouwerK43.thm4_splus_linear_identity (s W : Int) (hge : s ≤ 2 * W) :
    let x := s - W
    (2 * (s - 1) * W - s * (s - 1) = W * W - x * x - (W - x)) ∧
    (2 * (s - 1) * W - s * (s - 1) ≤ W * W - x * x) := by sorry
