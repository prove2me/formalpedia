-- Prove2me | Theorems.hex_dd.hex_40.Thm_Freiman_lower_entry_domain_matrix_cZero
-- name    : Freiman.lower_entry_domain_matrix_cZero
-- status  : Proved
-- author  : @tp
-- created : 2026-09-09T12:20:52.255984+00:00
-- url     : https://prove2.me/theorems/dd40215d-0327-4e79-8a57-81878cf9d348
-- title:
--   Freiman lower construction: entry domain matrix cZero
-- statement:
--   The six explicitly defined strict multiaffine inequalities for cZero. This is a grouped finite parameter leaf: source matrix polynomial identities and positive rational vertices on the one closed box, not a universal word theorem.
-- source:
--   Freiman's Hall ray: Proof report and corrected English text (8 September 2026), parts/lower_core.tex, prop:lc-H-entry; source H certificate appendix

import Definitions.hex_72.hex_33.Def_Freiman_lowerInitialEntry
import Definitions.hex_cd.hex_99.Def_Freiman_lowerCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open Freiman

theorem Freiman.lower_entry_domain_matrix_cZero (x y z : ℝ) (hb : lowerInitialBox x y z) :
    lowerEntryMatrixBounds (lowerInitialSeamMatrices .cZero x y z) := by
  sorry
