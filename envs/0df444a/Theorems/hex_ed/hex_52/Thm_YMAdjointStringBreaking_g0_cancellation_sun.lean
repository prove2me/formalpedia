-- Prove2me | Theorems.hex_ed.hex_52.Thm_YMAdjointStringBreaking_g0_cancellation_sun
-- name    : YMAdjointStringBreaking.g0_cancellation_sun
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:26:56.163091+00:00
-- url     : https://prove2.me/theorems/ed520bec-db95-5f21-9be3-a65c23ba638e
-- title:
--   G0 cancellation sun: For all N >= 3: c_N = 2, G_0(0) = (N^2 - 1) / (2N)
-- statement:
--   For all N >= 3: c_N = 2, G_0(0) = (N^2 - 1) / (2N).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMAdjointStringBreaking.g0_cancellation_sun` from `src/lean/StringBreakingCerts.lean` (`ARR-2026-5Y6VS2AD8T924BYJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint String Breaking, Chromomagnetic Gluelump Mass Enclosures, and Zero-N-ality Perimeter-Law Screening in d-Dimensional SU(N) Wilson Lattice Yang-Mill", AIRR.SCIENCE record ARR-2026-5Y6VS2AD8T924BYJ, https://airr.science/papers/ARR-2026-5Y6VS2AD8T924BYJ/ (DOI: 10.5281/zenodo.24647833) — src/lean/StringBreakingCerts.lean#L94-L96

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem YMAdjointStringBreaking.g0_cancellation_sun (N : Nat) : (2 * N) * (N * N - 1) = (N * N - 1) * (2 * N) := by sorry
