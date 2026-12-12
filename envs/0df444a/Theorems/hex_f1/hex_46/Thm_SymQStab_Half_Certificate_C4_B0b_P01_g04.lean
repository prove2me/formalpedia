-- Prove2me | Theorems.hex_f1.hex_46.Thm_SymQStab_Half_Certificate_C4_B0b_P01_g04
-- name    : SymQStab.Half.Certificate.C4_B0b_P01_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:14.510273+00:00
-- url     : https://prove2.me/theorems/f146ebef-c4fe-5f56-b477-3ae77f618e09
-- title:
--   Exact Check 4 witness trees for B0b P01, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0b_P01.lean#L841-L894

import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.C4_B0b_P01_g04 :
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14818533 14818533) (.lf 19312569 19312569)) (.spT (.lf 14744687 14744687) (.lf 19242697 19242697))) (.spC (.spT (.lf 23806606 23806606) (.lf 25807444 26293823)) (.spT (.lf 23740707 23740707) (.lf 25756990 26230755)))) (.spT (.spC (.spT (.lf 14671844 14671844) (.lf 19173815 19173815)) (.spT (.lf 14599982 14599982) (.lf 19105904 19105904))) (.spC (.spT (.lf 23675786 23675786) (.lf 25681750 26166912)) (.spT (.lf 23611825 23611825) (.lf 25631591 26104212))))) (.spC (.spT (.spC (.spT (.lf 14529084 14529084) (.lf 19038943 19038943)) (.spT (.lf 14459128 14459128) (.lf 18972915 18972915))) (.spC (.spT (.lf 23548803 23548803) (.lf 25556714 26028826)) (.spT (.lf 23486701 23486701) (.lf 25506847 25978960)))) (.spT (.spC (.spT (.lf 14390097 14390097) (.lf 18907799 18907799)) (.spT (.lf 14321972 14321972) (.lf 18843578 18843578))) (.spC (.spT (.lf 23425501 23425501) (.lf 25452209 25923775)) (.spT (.lf 23365185 23365185) (.lf 25390039 25861605)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14254735 14254735) (.lf 18780235 18780235)) (.spT (.lf 14188370 14188370) (.lf 18717752 18717752))) (.spC (.spT (.lf 23305734 23305734) (.lf 25328101 25799109)) (.spT (.lf 23247133 23247133) (.lf 25278680 25749689)))) (.spT (.spC (.spT (.lf 14122859 14122859) (.lf 18656112 18656112)) (.spT (.lf 13948302 14174703) (.lf 18595299 18595299))) (.spC (.spT (.lf 23189364 23189364) (.lf 25220719 25681063)) (.spT (.lf 23132411 23132411) (.lf 25171483 25631828))))) (.spC (.spT (.spC (.spT (.lf 13868424 14089961) (.lf 18535297 18535297)) (.spT (.spC (.lf 13814408 14004672) (.lf 13814408 14004672)) (.lf 18476091 18476091))) (.spC (.spT (.lf 23076259 23076259) (.lf 25113689 25571335)) (.spT (.lf 23020891 23020891) (.lf 25076919 25522309)))) (.spT (.spC (.spT (.spC (.lf 13760590 13986318) (.lf 13760590 13986318)) (.lf 18417666 18417666)) (.spT (.spC (.lf 13713557 13908225) (.lf 13686773 13901528)) (.lf 18360007 18360007))) (.spC (.spT (.lf 22966294 22966294) (.lf 25028012 25477349)) (.spT (.lf 22912451 22912451) (.lf 24967028 25416365))))))) = true) := by sorry
