-- Prove2me | Theorems.hex_f6.hex_0e.Thm_Airr_9MBSZ3_ym223_casimir_gap_identity
-- name    : Airr_9MBSZ3.ym223_casimir_gap_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:59:18.59797+00:00
-- url     : https://prove2.me/theorems/f60ec75d-ddce-53bb-99a6-5802a0bd9386
-- title:
--   Ym223 casimir gap identity: Theorem 4: Exact Casimir scaling ratios C_2(Lambda^k)/C_2(fund) = k(N-k)/(N-1)
-- statement:
--   Theorem 4: Exact Casimir scaling ratios C_2(Lambda^k)/C_2(fund) = k(N-k)/(N-1)
--       and strict subadditivity gaps k - C_2(Lambda^k)/C_2(fund) = k(k-1)/(N-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9MBSZ3.ym223_casimir_gap_identity` from `src/lean/Core.lean` (`ARR-2026-5CZBRCBAWK9MBSZ3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) W(F4) Osterwalder-Schrader Reflection-Positivity Dichotomy, Self-Adjoint Slab Transfer Matrix, and Certified Non-Perturbative k-String Binding, ", AIRR.SCIENCE record ARR-2026-5CZBRCBAWK9MBSZ3, https://airr.science/papers/ARR-2026-5CZBRCBAWK9MBSZ3/ â€” src/lean/Core.lean#L111-L136

theorem Airr_9MBSZ3.ym223_casimir_gap_identity (m r : Nat) :
    let k := m + 2
    let N := k + r + 1
    k * (N - k) + k * (k - 1) = k * (N - 1) := by sorry
