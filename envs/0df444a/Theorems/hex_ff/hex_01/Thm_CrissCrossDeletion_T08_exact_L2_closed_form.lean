-- Prove2me | Theorems.hex_ff.hex_01.Thm_CrissCrossDeletion_T08_exact_L2_closed_form
-- name    : CrissCrossDeletion.T08_exact_L2_closed_form
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:26:54.910897+00:00
-- url     : https://prove2.me/theorems/ff01bc8b-a78e-512b-a3a2-ebc97df1bde9
-- title:
--   T08 exact L2 closed form: T08: Exact Equality at L = 2: 4*(q-1)^2 + 2*q - 1 = 4*q^2 - 6*q + 3
-- statement:
--   T08: Exact Equality at L = 2: 4*(q-1)^2 + 2*q - 1 = 4*q^2 - 6*q + 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CrissCrossDeletion.T08_exact_L2_closed_form` from `src/lean/CrissCrossDeletionCert.lean` (`ARR-2026-23YD479AX282PBTJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean#L163-L177

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem CrissCrossDeletion.T08_exact_L2_closed_form (q : Nat) (hq : 2 ≤ q) :
    2 * 2 * (q - 1) * (q - 1) + 2 * q - 1 = 4 * q * q - 6 * q + 3 := by sorry
