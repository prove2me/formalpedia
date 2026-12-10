-- Prove2me | Theorems.hex_e1.hex_8a.Thm_FermionicKyFanMultigraph_thm3_A1_corner_factor
-- name    : FermionicKyFanMultigraph.thm3_A1_corner_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:34:59.803034+00:00
-- url     : https://prove2.me/theorems/e18ab6c6-fd9a-5189-8ed3-47d963ea6c8f
-- title:
--   Thm3 A1 corner factor: Case A1 corner (u, w) = (L, L + t) factorization: S^2 - L*t + (L - t)*S = (S + L)*(S - t)
-- statement:
--   Case A1 corner (u, w) = (L, L + t) factorization: S^2 - L*t + (L - t)*S = (S + L)*(S - t).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.thm3_A1_corner_factor` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L83-L86

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.thm3_A1_corner_factor (L t S : Int) :
    S * S - L * t + (L - t) * S = (S + L) * (S - t) := by sorry
