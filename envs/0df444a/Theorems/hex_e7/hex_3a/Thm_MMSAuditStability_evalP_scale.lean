-- Prove2me | Theorems.hex_e7.hex_3a.Thm_MMSAuditStability_evalP_scale
-- name    : MMSAuditStability.evalP_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:19:40.523691+00:00
-- url     : https://prove2.me/theorems/e73a45da-ae48-59d2-91fd-ee10fcb368a1
-- title:
--   Eval P scale (ARR-2026-512FGKBPZW99VAFE)
-- statement:
--   Formalized theorem `MMSAuditStability.evalP_scale` from **Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effective Stability Constants** (`ARR-2026-512FGKBPZW99VAFE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MMSAuditStabilitySharp.lean` (`ARR-2026-512FGKBPZW99VAFE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effec", AIRR.SCIENCE record ARR-2026-512FGKBPZW99VAFE, https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/ (DOI: 10.5281/zenodo.24731752) — lean/MMSAuditStabilitySharp.lean#L95-L101

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem MMSAuditStability.evalP_scale (x c : Int) (p : List Int) :
    evalP x (polyScale c p) = c * evalP x p := by sorry
