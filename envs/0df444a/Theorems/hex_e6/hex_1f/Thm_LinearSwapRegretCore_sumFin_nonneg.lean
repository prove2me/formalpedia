-- Prove2me | Theorems.hex_e6.hex_1f.Thm_LinearSwapRegretCore_sumFin_nonneg
-- name    : LinearSwapRegretCore.sumFin_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:52:53.119419+00:00
-- url     : https://prove2.me/theorems/e61fe483-7c97-5acb-a5e4-cda42af86875
-- title:
--   Sum Fin nonneg (ARR-2026-5G4EGTRH2N9FGTXD)
-- statement:
--   Formalized theorem `LinearSwapRegretCore.sumFin_nonneg` from **Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games** (`ARR-2026-5G4EGTRH2N9FGTXD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LinearSwapRegretCore.lean` (`ARR-2026-5G4EGTRH2N9FGTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games", AIRR.SCIENCE record ARR-2026-5G4EGTRH2N9FGTXD, https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/ (DOI: 10.5281/zenodo.24646550) â€” lean/LinearSwapRegretCore.lean#L28-L35

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem LinearSwapRegretCore.sumFin_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by sorry
