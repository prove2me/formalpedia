-- Prove2me | Theorems.hex_e6.hex_a2.Thm_HodgeChi_chi_n2
-- name    : HodgeChi.chi_n2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:47.332511+00:00
-- url     : https://prove2.me/theorems/e6a20f76-bb97-5acb-a6c3-5f9cce335e26
-- title:
--   Hodge Chi: chi n2
-- statement:
--   n=2 (superficies): χ = d³ − 4d² + 6d, coincide con la binomial 6d − 4d² + d³.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L20-L21
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L20-L21

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.chi_n2 (d : ℚ) :
    d ^ 3 - 4 * d ^ 2 + 6 * d = 6 * d - 4 * d ^ 2 + d ^ 3 := by sorry
