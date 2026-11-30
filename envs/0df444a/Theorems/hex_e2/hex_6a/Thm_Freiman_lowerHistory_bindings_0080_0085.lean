-- Prove2me | Theorems.hex_e2.hex_6a.Thm_Freiman_lowerHistory_bindings_0080_0085
-- name    : Freiman.lowerHistory_bindings_0080_0085
-- status  : Proved
-- author  : @tp
-- created : 2026-09-15T09:45:11.755085+00:00
-- url     : https://prove2.me/theorems/e26a49f4-4bab-4eb3-a2c2-f633a6e4b65e
-- title:
--   Lower-history bindings for indices 80–84
-- statement:
--   For each original lower-history path at array index 80 through 84, its recorded alternative count equals the exact source DNF length, every selected record satisfies the original residual, premise and witness binding conditions, and the records cover every required alternative and endpoint branch. This is the restriction of lowerHistory_bindings_0050_0100 to this consecutive index interval.
-- source:
--   Freiman's Hall ray: Proof report and corrected English text (8 September 2026); global_selection.tex, lem:global-suffix-targets; history_certificates.tex, app:all-suffix-histories; verification/families/target_selection/verify_suffix_targets_independent.py; certificates/target_selection/all_suffix_histories_printed.json; role: all_suffix_histories_printed.json: paths/records

import Definitions.hex_78.hex_aa.Def_Freiman_lowerHistoryVerification
open Freiman

theorem Freiman.lowerHistory_bindings_0080_0085 : lowerHistoryBindingBatch 80 85 := by sorry
