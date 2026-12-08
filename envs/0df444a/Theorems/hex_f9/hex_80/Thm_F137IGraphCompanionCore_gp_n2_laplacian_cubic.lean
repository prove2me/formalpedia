-- Prove2me | Theorems.hex_f9.hex_80.Thm_F137IGraphCompanionCore_gp_n2_laplacian_cubic
-- name    : F137IGraphCompanionCore.gp_n2_laplacian_cubic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:59:57.325399+00:00
-- url     : https://prove2.me/theorems/f980d043-bc7a-5875-9955-6a9879a0637d
-- title:
--   Gp n2 laplacian cubic: 3. Normalized GP(n,2) Laplacian Chebyshev cubic evaluation: (3 - z)*(5 - z^2) - 1 = z^3 - 3*z^2 - 5*z + 14
-- statement:
--   3. Normalized GP(n,2) Laplacian Chebyshev cubic evaluation: (3 - z)*(5 - z^2) - 1 = z^3 - 3*z^2 - 5*z + 14.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F137IGraphCompanionCore.gp_n2_laplacian_cubic` from `src/lean/IGraphCompanionSNFCore.lean` (`ARR-2026-3N4154DY2F94CB1Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Generalized Petersen Graphs and Arbitrary I-Graphs Across A, L, and Q: Unit-Spoke Companion Collapse, Exact 2-Adic Bipartite Swit", AIRR.SCIENCE record ARR-2026-3N4154DY2F94CB1Q, https://airr.science/papers/ARR-2026-3N4154DY2F94CB1Q/ â€” src/lean/IGraphCompanionSNFCore.lean#L19-L25

theorem F137IGraphCompanionCore.gp_n2_laplacian_cubic (z : Int) :
    (3 - z) * (5 - z * z) - 1 = z * (z * z) - 3 * (z * z) - 5 * z + 14 := by sorry
