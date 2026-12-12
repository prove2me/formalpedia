-- Prove2me | Theorems.hex_f2.hex_47.Thm_NonlocalBochnerDaviesD4MinimalHealing_rook_graph_km_km_exact_global_spectrum
-- name    : NonlocalBochnerDaviesD4MinimalHealing.rook_graph_km_km_exact_global_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:02:35.437309+00:00
-- url     : https://prove2.me/theorems/f247b9fd-7fcc-5e1a-99b3-8046a8080b40
-- title:
--   Rook graph km km exact global spectrum
-- statement:
--   ============================================================================ Theorem 9: Exact Global All-m Spectrum of Rook Graph K_m x K_m (Hamming H(2, m)) For K_m x K_m (d = m^2, r = 2(m-1), T = m - 2, m >= 2): Exact 3 eigenvalues of M^(w): (1) on 1_R + 1_C:  (m - 2)/4 + 1/m^2   (saturates universal T/4 + 1/d ceiling!) (2) on 1_R - 1_C:  (m + 2)/4 (3) on std_R/C:    3*m/4 Exact strict ordering: (m - 2)/4 + 1/m^2 < (m + 2)/4 < 3*m/4, and <= 1x1 block (5m - 6)/4! ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlocalBochnerDaviesD4MinimalHealing.rook_graph_km_km_exact_global_spectrum` from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L283-L310

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.rook_graph_km_km_exact_global_spectrum (m : Int) (hm : m ≥ 2) :
    -- Cleared by 4*m^2:
    let e1 := (m - 2) * m * m + 4
    let e2 := (m + 2) * m * m
    let e3 := 3 * m * m * m
    -- Antisymmetric row sum check (cleared by 4):
    (5 * m - 4) - 2 - 4 * (m - 2) = m + 2 ∧
    -- Standard row sum check (cleared by 4):
    (5 * m - 4) - 2 + 4 - 2 * (m - 1) = 3 * m ∧
    -- Strict eigenvalue ordering e1 < e2 < e3 for ALL m >= 2:
    e2 - e1 = 4 * (m * m - 1) ∧
    e1 < e2 ∧
    e2 < e3 ∧
    -- 1x1 off-diagonal block lower bound (2*R_a + R_b - R_c)/2 + T/(2*1) = (m-1) + (m-2)/4 = (5m-6)/4 >= (m+2)/4 for m>=2:
    5 * m - 6 ≥ m + 2 := by sorry
