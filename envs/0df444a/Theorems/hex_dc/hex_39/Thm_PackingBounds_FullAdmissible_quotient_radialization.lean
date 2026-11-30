-- Prove2me | Theorems.hex_dc.hex_39.Thm_PackingBounds_FullAdmissible_quotient_radialization
-- name    : PackingBounds.FullAdmissible.quotient_radialization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:05.603159+00:00
-- url     : https://prove2.me/theorems/dc39ac8d-c638-4d3c-80d9-fa9c03b0412f
-- title:
--   PackingBounds.FullAdmissible.quotient_radialization
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option maxHeartbeats 1600000
noncomputable section
open Filter
open scoped FourierTransform SchwartzMap Topology
open PackingBounds

theorem PackingBounds.FullAdmissible.quotient_radialization {d : ℕ}
    (f : FullAdmissible d) :
    CohnElkies.quotient f.radialization = fullQuotient f := by sorry
