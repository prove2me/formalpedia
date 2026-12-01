-- Prove2me | Theorems.hex_e2.hex_09.Thm_HodgeChi_cota_lt_pg
-- name    : HodgeChi.cota_lt_pg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:59.96391+00:00
-- url     : https://prove2.me/theorems/e20974ca-32be-57e6-9a3f-5f3e842499e9
-- title:
--   Hodge Chi: cota lt pg
-- statement:
--   Para d≥5 (m≥4) la cota es ESTRICTA: la ventana de incertidumbre ya se
--       abrió. Misma inducción, ahora arrancando en m=4 (d=5), donde 2 < 4.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L330-L337
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L330-L337

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.cota_lt_pg (m : ℕ) (hm : 4 ≤ m) : m - 2 < pg m 2 := by sorry
