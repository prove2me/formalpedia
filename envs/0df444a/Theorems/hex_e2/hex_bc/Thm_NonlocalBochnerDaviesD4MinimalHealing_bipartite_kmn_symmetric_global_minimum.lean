-- Prove2me | Theorems.hex_e2.hex_bc.Thm_NonlocalBochnerDaviesD4MinimalHealing_bipartite_kmn_symmetric_global_minimum
-- name    : NonlocalBochnerDaviesD4MinimalHealing.bipartite_kmn_symmetric_global_minimum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:02:23.244462+00:00
-- url     : https://prove2.me/theorems/e2bc139b-eb73-508a-9389-a2979ffe95c4
-- title:
--   Bipartite kmn symmetric global minimum
-- statement:
--   ============================================================================ Theorem 7: Exact Global All-(m, n) Dominance for Symmetric K_{m, n} (n >= m >= 1) At a = b = 1/2 with n >= m >= 1: kappa_B(K_{m,n}) = (m - n)/4 + n/(m^2 + n^2) We prove for ALL n >= m >= 1: (1) kappa_B <= eig(1^perp)_B = (3n - m)/4 (2) kappa_B <= eig(1)_A      = (n - m)/4 + m/(m^2 + n^2) (3) kappa_B <= eig(1^perp)_A = (3m - n)/4 (which equals the 1x1 off-diag lower bound!) (4) Balanced m = n: kappa_B = 1/(2m) (saturates universal 1/|V| ceiling!) (5) Star slice m = 1, n = d - 1: recovers Cycle 17 exact star formula -d*(d^2 - 4*d + 2) / (4*(d^2 - 2*d + 2))! ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlocalBochnerDaviesD4MinimalHealing.bipartite_kmn_symmetric_global_minimum` from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L195-L242

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.bipartite_kmn_symmetric_global_minimum (m n : Int) (hm : m ≥ 1) (hmn : n ≥ m) :
    let D := m * m + n * n
    let numB := (m - n) * D + 4 * n
    let numA := (n - m) * D + 4 * m
    D > 0 ∧
    -- (1) kappa_B <= (3n - m)/4  <=>  (3n - m)*D - numB = 2*((2n - m)*D - 2n) >= 0
    (3 * n - m) * D - numB = 2 * ((2 * n - m) * D - 2 * n) ∧
    (3 * n - m) * D - numB ≥ 0 ∧
    -- (2) kappa_B <= kappa_A     <=>  numA - numB = 2*(n - m)*(D - 2) >= 0
    numA - numB = 2 * (n - m) * (D - 2) ∧
    numA - numB ≥ 0 ∧
    -- (3) kappa_B <= (3m - n)/4  <=>  (3m - n)*D - numB = 2*(m*D - 2*n) >= 0
    (3 * m - n) * D - numB = 2 * (m * D - 2 * n) ∧
    (3 * m - n) * D - numB ≥ 0 ∧
    -- (4) Balanced m = n: numB = 4*m and 4*D = 8*m^2 (ratio 1/(2m))
    (n = m → numB = 4 * m ∧ 4 * D = 8 * m * m) ∧
    -- (5) Star slice m = 1 (with d = n + 1): numB = -(n+1)*((n+1)^2 - 4*(n+1) + 2)
    (m = 1 → numB = -(n + 1) * ((n + 1) * (n + 1) - 4 * (n + 1) + 2) ∧
             D = (n + 1) * (n + 1) - 2 * (n + 1) + 2) := by sorry
