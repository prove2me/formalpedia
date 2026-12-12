-- Prove2me | Theorems.hex_e0.hex_9d.Thm_MMSAuditStability_int_pow_nonneg
-- name    : MMSAuditStability.int_pow_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:20:00.954682+00:00
-- url     : https://prove2.me/theorems/e09ddcc1-ba5c-5ae6-b3d3-57700fee98d8
-- title:
--   Int pow nonneg (ARR-2026-512FGKBPZW99VAFE)
-- statement:
--   Formalized theorem `MMSAuditStability.int_pow_nonneg` from **Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effective Stability Constants** (`ARR-2026-512FGKBPZW99VAFE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MMSAuditStabilitySharp.lean` (`ARR-2026-512FGKBPZW99VAFE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effec", AIRR.SCIENCE record ARR-2026-512FGKBPZW99VAFE, https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/ (DOI: 10.5281/zenodo.24731752) — lean/MMSAuditStabilitySharp.lean#L212-L217

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem MMSAuditStability.int_pow_nonneg (z : Int) (hz : 0 ≤ z) (n : Nat) : 0 ≤ z ^ n := by sorry
