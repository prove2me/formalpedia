-- Prove2me | Theorems.hex_ee.hex_65.Thm_HodgeChi_genus_degree
-- name    : HodgeChi.genus_degree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:24.119041+00:00
-- url     : https://prove2.me/theorems/ee65230a-ae56-5dcc-8809-1c4bc886c6e0
-- title:
--   Hodge Chi: genus degree
-- statement:
--   Fórmula género–grado: una curva plana lisa de grado d = m+1 tiene género
--       g = C(m,2) = m(m−1)/2. (`Nat.choose_two_right`.)
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L119-L120
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L119-L120

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.genus_degree (m : ℕ) : pg m 1 = m * (m - 1) / 2 := by sorry
