-- Prove2me | Theorems.hex_e1.hex_96.Thm_SymQStab_Half_Certificate_cover_C2_B0b
-- name    : SymQStab.Half.Certificate.cover_C2_B0b
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:20.626925+00:00
-- url     : https://prove2.me/theorems/e196b280-d599-5fbb-a141-846b3f2d64bf
-- title:
--   Validated two-point certificate for band 0b
-- statement:
--   The interval checker validates the released rectangle subdivision for this correlation band in Appendix F.3.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C2_B0b.lean

import Definitions.hex_c5.hex_3d.Def_YuHalf_Cert_Data_C2_B0b_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.Check2Eval YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.cover_C2_B0b : C2BandHolds bandC2_B0b := by sorry
