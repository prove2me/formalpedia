-- Prove2me | Theorems.hex_e5.hex_fc.Thm_unitIAux_interp_left_le_of_le
-- name    : unitIAux.interp_left_le_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:22.684415+00:00
-- url     : https://prove2.me/theorems/e5fce492-14fe-5c84-a4f4-f51c8f821865
-- title:
--   unit IAux: interp left le of le
-- statement:
--   The unit IAux construction uses the interp left le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L37-L39
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L37-L39

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
set_option autoImplicit true
open scoped unitInterval
open unitIAux

theorem unitIAux.interp_left_le_of_le (T : I) {a b : I} (hab : a ≤ b) : (σ T : ℝ) * ↑a + ↑T ≤ (σ T : ℝ) * ↑b + ↑T := by sorry
