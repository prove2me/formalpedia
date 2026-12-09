-- Prove2me | Theorems.hex_df.hex_ea.Thm_Airr_8XVA1F_ym224_tomboulis_yaffe_factor_bounds
-- name    : Airr_8XVA1F.ym224_tomboulis_yaffe_factor_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:39:58.9367+00:00
-- url     : https://prove2.me/theorems/dfea6eb3-9a92-55f0-bf68-5f83b5d9f821
-- title:
--   Ym224 tomboulis yaffe factor bounds: Theorem 2: Exact Tomboulis-Yaffe SU(N) factor (N-1) < N and 2*(N-1) >= N for all N >= 2
-- statement:
--   Theorem 2: Exact Tomboulis-Yaffe SU(N) factor (N-1) < N and 2*(N-1) >= N for all N >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8XVA1F.ym224_tomboulis_yaffe_factor_bounds` from `src/lean/Core.lean` (`ARR-2026-2AEFVB7NTX8XVA1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) 't Hooft Magnetic-Vortex Free Energy, Electric-Magnetic Z_N Fourier Duality via Transfer-Matrix Positivity, Exact Tomboulis-Yaffe Confinement Tr", AIRR.SCIENCE record ARR-2026-2AEFVB7NTX8XVA1F, https://airr.science/papers/ARR-2026-2AEFVB7NTX8XVA1F/ â€” src/lean/Core.lean#L92-L111

theorem Airr_8XVA1F.ym224_tomboulis_yaffe_factor_bounds (k : Nat) :
    let N := k + 2
    (N - 1 < N) ∧ (N ≤ 2 * (N - 1)) := by sorry
