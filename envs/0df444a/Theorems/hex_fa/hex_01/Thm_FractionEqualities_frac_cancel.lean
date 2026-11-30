-- Prove2me | Theorems.hex_fa.hex_01.Thm_FractionEqualities_frac_cancel
-- name    : FractionEqualities.frac_cancel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:10:25.968356+00:00
-- url     : https://prove2.me/theorems/fa015bee-d8fb-5446-aad8-4bf495abf738
-- title:
--   Fraction Equalities: frac cancel
-- statement:
--   The Fraction Equalities construction uses the frac cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L10-L13
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L10-L13

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
set_option autoImplicit true
open FractionEqualities

theorem FractionEqualities.frac_cancel {a b c : ℝ} (hb : b ≠ 0) : (a / b) * (b / c) = a / c := by sorry
